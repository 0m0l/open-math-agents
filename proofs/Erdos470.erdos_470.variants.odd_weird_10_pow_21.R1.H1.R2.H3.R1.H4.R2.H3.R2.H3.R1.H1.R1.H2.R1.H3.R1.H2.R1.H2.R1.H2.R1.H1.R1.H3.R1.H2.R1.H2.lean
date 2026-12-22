import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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

private def limit (N D : ℕ) := max 45 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 1*N*45*(4000000*45) ∨ N≤D ∨
  let u := limit N D
  10^21 ≤ 1*N*u*(4000000*45) ∨
  D*(u+1)*(4000000*45+1) ≤ N*u*(4000000*45) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(4000000*45+1) ≤ N*u^2*(4000000*45))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 45 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 1*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 1*N) (sz : 10^21 ≤ B*45^3*(4000000*45)) :
    q ≤ 4000000*p := by
  by_contra! h
  have tq : 4000000*45 ≤ q := by omega
  have pp : 45 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 4000000*45 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 45^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<45) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 45^3 ≤ p^a*q^(b-1) := by
      have l : 45^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 45^3=45*45^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 45 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(4000000*45+1) ≤ N*p^a*(4000000*45) := by
    have t : D*(u+1)*(4000000*45+1) ≤ N*u*(4000000*45) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(4000000*45+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-4000000*45 ≤ q-4000000*45 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    45 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    1*(N*p^a)*m < 10^21 → N*p^a*m+3 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 45 n)
    (cap : 10^21 ≤ 1*(N*(45+2*n)^a)*(45+2*n) ∨
      D*(45+2*n)^2 ≤ N*(44+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 45+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (44+2*n) (by omega)
      rw [show 44+2*n+1 = 45+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (44+2*n)^2*x) eq
      have pos : 0 < (44+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-22) (by omega)
  rw [show 45+2*(k-22)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ (N*44^2 < D*45^2 → 1<Nat.gcd N D) ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧ (D<N → N*44^2 < D*45^2 → 1<Nat.gcd N D) ∧
    (N≤D ∨ D*45^2≤N*44^2 ∨ (¬ x ∣ 3 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 1*N*45^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ N*xs.prod*45^2) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ (N*x^k)*xs.prod*45^2) :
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
private lemma z_1_1_1_1_1_21_45 : safe 4843102341 4710389760 1 45 14 :=
  scan_sound 4843102341 4710389760 1 45 [(3,0),(52358847689,0),(7,0),(3,0),(79315284011,0),(5,0),(3,0),(78434663237,0),(90637700083,0),(3,0),(5,0),(51,0),(3,0),(72343200353,0)] (by decide)
private lemma b_1_1_1_1_1_21 : barrier 4843102341 4710389760 1 := block (n:=14) z_1_1_1_1_1_21_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_22_45 : safe 4843102341 4710389760 2 45 14 :=
  scan_sound 4843102341 4710389760 2 45 [(3,0),(3251984499847,0),(7,0),(3,0),(21,0),(5,0),(3,0),(2773327243903,0),(3052016639983,0),(3,0),(5,0),(21,0),(3,0),(2993642316823,0)] (by decide)
private lemma b_1_1_1_1_1_22 : barrier 4843102341 4710389760 2 := block (n:=14) z_1_1_1_1_1_22_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_23_45 : safe 4843102341 4710389760 3 45 14 :=
  scan_sound 4843102341 4710389760 3 45 [(3,0),(51,0),(7,0),(3,0),(161589621958979,0),(5,0),(3,0),(169408723406477,0),(16801105680283,0),(3,0),(5,0),(51,0),(3,0),(519942610048433,0)] (by decide)
private lemma b_1_1_1_1_1_23 : barrier 4843102341 4710389760 3 := block (n:=14) z_1_1_1_1_1_23_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_24_45 : safe 4843102341 4710389760 4 45 14 :=
  scan_sound 4843102341 4710389760 4 45 [(3,0),(33,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(5084729156347063,0),(3,0),(5,0),(24807535548213943,0),(3,0),(33,0)] (by decide)
private lemma b_1_1_1_1_1_24 : barrier 4843102341 4710389760 4 := block (n:=14) z_1_1_1_1_1_24_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_25_45 : safe 4843102341 4710389760 5 45 14 :=
  scan_sound 4843102341 4710389760 5 45 [(3,0),(21,0),(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(357,0),(3,0),(727455046010593793,0)] (by decide)
private lemma b_1_1_1_1_1_25 : barrier 4843102341 4710389760 5 := block (n:=14) z_1_1_1_1_1_25_45 (by decide)
private lemma b_1_1_1_1_1_26 : barrier 4843102341 4710389760 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1_2 : certified 4843102341 4710389760 [] := by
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

private lemma row_1_1_1_1_1 : certified 2619309 2488320 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase row_1_1_1_1_1_2 (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 965404191007 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_1_1_2 : certified 75959961 72244224 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 11934834131 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 44252131423595 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_1_1_3 : certified 2202838869 2095165440 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 630582287023 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1448894616901927 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_1_4 : certified 63882327201 60759880704 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 4141770541115 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 8656631655845651 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_1_5 : certified 1852587488829 1762036623360 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 312490881627703 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_1_6 : certified 53725037176041 51099062160384 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_1_7 : certified 1558026078105189 1481872802734080 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_1 : certified 90321 82944 [29, 43] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase row_1_1_1_1_3 (takeCase row_1_1_1_1_4 (takeCase row_1_1_1_1_5 (takeCase row_1_1_1_1_6 (takeCase row_1_1_1_1_7 (capEnd (by decide)))))))))

private lemma row_1_1_1_2_1 : certified 60244107 57335040 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_1_2_2 : certified 1747079103 1664627328 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_2_3 : certified 50665293987 48276103680 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_2_4 : certified 1469293525623 1400008917888 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_2_5 : certified 42609512243067 40600260529920 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_2_6 : certified 1235675855048943 1177407557278848 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_2 : certified 2077383 1911168 [29, 43] := branch (takeCase row_1_1_1_2_1 (takeCase row_1_1_1_2_2 (takeCase row_1_1_1_2_3 (takeCase row_1_1_1_2_4 (takeCase row_1_1_1_2_5 (takeCase row_1_1_1_2_6 (capEnd (by decide))))))))

private lemma row_1_1_1_3_1 : certified 1385614461 1318809600 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 201081406327 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 644464323301423 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3_2 : certified 40182819369 38289438720 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 23188097363363 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 40550154428358587 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3_3 : certified 1165301761701 1110437683200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 390508091642047 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_3_4 : certified 33793751089329 32202736773120 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 18843103579727243 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_3_5 : certified 980018781590541 933879410380800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_3 : certified 47779809 43960320 [29, 43] := branch (takeCase row_1_1_1_3_1 (takeCase row_1_1_1_3_2 (takeCase row_1_1_1_3_3 (takeCase row_1_1_1_3_4 (takeCase row_1_1_1_3_5 (capEnd (by decide)))))))

private lemma row_1_1_1_4_1 : certified 31869132603 30332724480 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 16524532543649 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 24417170835530921 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4_2 : certified 924204845487 880660100736 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 213441245886805 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4_3 : certified 26801940519123 25540154012160 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 4356440487846809 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_4_4 : certified 777256275054567 740665477443456 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_4 : certified 1098935607 1011090816 [29, 43] := branch (takeCase row_1_1_1_4_1 (takeCase row_1_1_1_4_2 (takeCase row_1_1_1_4_3 (takeCase row_1_1_1_4_4 (capEnd (by decide))))))

private lemma row_1_1_1_5_1 : certified 732990049869 697652766720 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5_2 : certified 21256711446201 20255185327104 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5_3 : certified 616444631939829 587423629578240 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_5 : certified 25275518961 23255092224 [29, 43] := branch (takeCase row_1_1_1_5_1 (takeCase row_1_1_1_5_2 (takeCase row_1_1_1_5_3 (capEnd (by decide)))))

private lemma row_1_1_1_6_1 : certified 16858771146987 16046013738240 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6_2 : certified 488904363262623 465869265533568 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_6 : certified 581336936103 534867124608 [29, 43] := branch (takeCase row_1_1_1_6_1 (takeCase row_1_1_1_6_2 (capEnd (by decide))))

private lemma row_1_1_1_7_1 : certified 387751736380701 369058316083200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_7_2 : certified 11244800355040329 10714993110282240 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_7 : certified 13370749530369 12301943869440 [29, 43] := branch (takeCase row_1_1_1_7_1 (takeCase row_1_1_1_7_2 (capEnd (by decide))))

private lemma row_1_1_1_8_1 : certified 8918289936756123 8488341270017280 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_8 : certified 307527239198487 282944709000576 [29, 43] := branch (takeCase row_1_1_1_8_1 (capEnd (by decide)))

private lemma row_1_1_1 : certified 3927 3456 [23, 29, 43] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase row_1_1_1_7 (takeCase row_1_1_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_21_45 : safe 82332739797 80338314240 1 45 19 :=
  scan_sound 82332739797 80338314240 1 45 [(3,0),(798612425017,0),(7,0),(3,0),(1178106818683,0),(5,0),(3,0),(908516047861,0),(1308077660099,0),(3,0),(5,0),(51,0),(3,0),(736859630929,0),(908896703423,0),(3,0),(7,0),(1044610632281,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_21 : barrier 82332739797 80338314240 1 := block (n:=19) z_1_1_2_1_1_21_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_22_45 : safe 82332739797 80338314240 2 45 19 :=
  scan_sound 82332739797 80338314240 2 45 [(3,0),(55548429927191,0),(7,0),(3,0),(21,0),(5,0),(3,0),(90519459845519,0),(1518897392639,0),(3,0),(5,0),(21,0),(3,0),(71300637050279,0),(123070204924871,0),(3,0),(7,0),(903,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_22 : barrier 82332739797 80338314240 2 := block (n:=19) z_1_1_2_1_1_22_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_23_45 : safe 82332739797 80338314240 3 45 19 :=
  scan_sound 82332739797 80338314240 3 45 [(3,0),(51,0),(7,0),(3,0),(1080858485434387,0),(5,0),(3,0),(3306360625480381,0),(2441383786707179,0),(3,0),(5,0),(51,0),(3,0),(149799467326369,0),(8209991592616847,0),(3,0),(7,0),(6171599851246841,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_23 : barrier 82332739797 80338314240 3 := block (n:=19) z_1_1_2_1_1_23_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_24_45 : safe 82332739797 80338314240 4 45 19 :=
  scan_sound 82332739797 80338314240 4 45 [(3,0),(33,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(229915349139053639,0),(3,0),(5,0),(312470368822522439,0),(3,0),(33,0),(189956815664000279,0),(3,0),(7,0),(832657522894188599,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_24 : barrier 82332739797 80338314240 4 := block (n:=19) z_1_1_2_1_1_24_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_25_45 : safe 82332739797 80338314240 5 45 2 :=
  scan_sound 82332739797 80338314240 5 45 [(3,0),(21,0)] (by decide)
private lemma b_1_1_2_1_1_25 : barrier 82332739797 80338314240 5 := block (n:=2) z_1_1_2_1_1_25_45 (by decide)
private lemma b_1_1_2_1_1_26 : barrier 82332739797 80338314240 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1_2 : certified 82332739797 80338314240 [] := by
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

private lemma row_1_1_2_1_1 : certified 44528253 42439680 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase row_1_1_2_1_1_2 (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 6223730855471 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_2_1_2 : certified 1291319337 1232165376 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 322486322083 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 669759337715131 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_1_3 : certified 37448260773 35734210560 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 9442653623999 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 7898042999852471 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_1_4 : certified 1085999562417 1036293520896 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 327382178054539 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_1_5 : certified 31493987310093 30052513520640 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 10112191338615239 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_1_6 : certified 913325631992697 871522893513216 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_1 : certified 1535457 1414656 [29, 43] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase row_1_1_2_1_3 (takeCase row_1_1_2_1_4 (takeCase row_1_1_2_1_5 (takeCase row_1_1_2_1_6 (capEnd (by decide))))))))

private lemma row_1_1_2_2_1 : certified 1024149819 977880960 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2_2 : certified 29700344751 28391143872 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2_3 : certified 861309997779 823375768320 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_2_4 : certified 24977989935591 23877929877312 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_2_5 : certified 724361708132139 692459999038080 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_2 : certified 35315511 32596032 [29, 43] := branch (takeCase row_1_1_2_2_1 (takeCase row_1_1_2_2_2 (takeCase row_1_1_2_2_3 (takeCase row_1_1_2_2_4 (takeCase row_1_1_2_2_5 (capEnd (by decide)))))))

private lemma row_1_1_2_3_1 : certified 23555445837 22493030400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1961714170631 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 18582759267961919 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3_2 : certified 683107929273 653047649280 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 320505476427379 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3_3 : certified 19810129948917 18939131596800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 6897023046742991 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_3_4 : certified 574493768518593 549235566074880 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_3 : certified 812256753 749767680 [29, 43] := branch (takeCase row_1_1_2_3_1 (takeCase row_1_1_2_3_2 (takeCase row_1_1_2_3_3 (takeCase row_1_1_2_3_4 (capEnd (by decide))))))

private lemma row_1_1_2_4_1 : certified 541775254251 517341467520 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 55201887242257 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4_2 : certified 15711482373279 15020147273664 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 7794122699017925 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4_3 : certified 455632988825091 435601515651840 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_4 : certified 18681905319 17244715584 [29, 43] := branch (takeCase row_1_1_2_4_1 (takeCase row_1_1_2_4_2 (takeCase row_1_1_2_4_3 (capEnd (by decide)))))

private lemma row_1_1_2_5_1 : certified 12460830847773 11898855521280 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5_2 : certified 361364094585417 345463438634496 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_5_3 : certified 10479558742977093 10018836348917760 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_5 : certified 429683822337 396628517376 [29, 43] := branch (takeCase row_1_1_2_5_1 (takeCase row_1_1_2_5_2 (takeCase row_1_1_2_5_3 (capEnd (by decide)))))

private lemma row_1_1_2_6_1 : certified 286599109498779 273673678757760 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_6_2 : certified 8311374175464591 7945659139933632 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_6 : certified 9882727913751 9122455958592 [29, 43] := branch (takeCase row_1_1_2_6_1 (takeCase row_1_1_2_6_2 (capEnd (by decide))))

private lemma row_1_1_2_7_1 : certified 6591779518471917 6294494613196800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_7 : certified 227302742016273 209816487106560 [29, 43] := branch (takeCase row_1_1_2_7_1 (capEnd (by decide)))

private lemma row_1_1_2 : certified 66759 58944 [23, 29, 43] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase row_1_1_2_7 (capEnd (by decide)))))))))

private lemma row_1_1_3_1_1 : certified 756980301 721612800 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_3_1_2 : certified 21952428729 20950824960 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_1_3 : certified 636620433141 607597977600 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_1_4 : certified 18461992561089 17620365404160 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_1_5 : certified 535397784271581 510990620774400 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_1 : certified 26102769 24053760 [29, 43] := branch (takeCase row_1_1_3_1_1 (takeCase row_1_1_3_1_2 (takeCase row_1_1_3_1_3 (takeCase row_1_1_3_1_4 (takeCase row_1_1_3_1_5 (capEnd (by decide)))))))

private lemma row_1_1_3_2_1 : certified 17410546923 16627161600 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2_2 : certified 504905860767 482741925120 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2_3 : certified 14642269962243 14000070067200 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_2_4 : certified 424625828905047 406002586187520 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_2 : certified 600363687 554238720 [29, 43] := branch (takeCase row_1_1_3_2_1 (takeCase row_1_1_3_2_2 (takeCase row_1_1_3_2_3 (takeCase row_1_1_3_2_4 (capEnd (by decide))))))

private lemma row_1_1_3_3_1 : certified 400442579229 382454784000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3_2 : certified 11612834797641 11103937228800 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3_3 : certified 336772209131589 322026928128000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_3_4 : certified 9766394064816081 9338793664204800 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_3 : certified 13808364801 12748492800 [29, 43] := branch (takeCase row_1_1_3_3_1 (takeCase row_1_1_3_3_2 (takeCase row_1_1_3_3_3 (takeCase row_1_1_3_3_4 (capEnd (by decide))))))

private lemma row_1_1_3_4_1 : certified 9210179322267 8796490099200 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4_2 : certified 267095200345743 255391429213440 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_4_3 : certified 7745760810026547 7406644663526400 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_4 : certified 317592390423 293216336640 [29, 43] := branch (takeCase row_1_1_3_4_1 (takeCase row_1_1_3_4_2 (takeCase row_1_1_3_4_3 (capEnd (by decide)))))

private lemma row_1_1_3_5_1 : certified 211834124412141 202319302348800 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_5_2 : certified 6143189607952089 5874003744860160 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 7304624979729 6743976744960 [29, 43] := branch (takeCase row_1_1_3_5_1 (takeCase row_1_1_3_5_2 (capEnd (by decide))))

private lemma row_1_1_3_6_1 : certified 4872184861479243 4653343984089600 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_6 : certified 168006374533767 155111466136320 [29, 43] := branch (takeCase row_1_1_3_6_1 (capEnd (by decide)))

private lemma row_1_1_3 : certified 1134903 1002240 [23, 29, 43] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase row_1_1_3_6 (capEnd (by decide))))))))

private lemma row_1_1_4_1_1 : certified 12868665117 12267555840 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 6349489642391 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 164471843779919 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_4_1_2 : certified 373191288393 356168037888 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 97370784745027 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_1_3 : certified 10822547363397 10329282017280 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 6125542678897631 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_1_4 : certified 313853873538513 299549587419648 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_1_5 : certified 9101762332616877 8686938444088320 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_1 : certified 443747073 408918528 [29, 43] := branch (takeCase row_1_1_4_1_1 (takeCase row_1_1_4_1_2 (takeCase row_1_1_4_1_3 (takeCase row_1_1_4_1_4 (takeCase row_1_1_4_1_5 (capEnd (by decide)))))))

private lemma row_1_1_4_2_1 : certified 295979297691 282664932480 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2_2 : certified 8583399633039 8206705206336 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2_3 : certified 248918589358131 238003873148160 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2_4 : certified 7218639091385799 6902121743461056 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_2 : certified 10206182679 9422164416 [29, 43] := branch (takeCase row_1_1_4_2_1 (takeCase row_1_1_4_2_2 (takeCase row_1_1_4_2_3 (takeCase row_1_1_4_2_4 (capEnd (by decide))))))

private lemma row_1_1_4_3_1 : certified 6807523846893 6501804595200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 185338247171879 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3_2 : certified 197418191559897 188769060080640 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 104774579466423571 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3_3 : certified 5725127555237013 5474519469158400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_3 : certified 234742201617 216726819840 [29, 43] := branch (takeCase row_1_1_4_3_1 (takeCase row_1_1_4_3_2 (takeCase row_1_1_4_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_4_1 : certified 156573048478539 149542016837760 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 86438144051100913 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4_2 : certified 4540618405877631 4341703222189632 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 5399070637191 4984733894592 [29, 43] := branch (takeCase row_1_1_4_4_1 (takeCase row_1_1_4_4_2 (capEnd (by decide))))

private lemma row_1_1_4_5_1 : certified 3601180115006397 3439466898416640 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_5 : certified 124178624655393 114648896613888 [29, 43] := branch (takeCase row_1_1_4_5_1 (capEnd (by decide)))

private lemma row_1_1_4 : certified 19293351 17038272 [23, 29, 43] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase row_1_1_4_5 (capEnd (by decide)))))))

private lemma row_1_1_5_1_1 : certified 218767306989 208548587520 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_1_2 : certified 6344251902681 6054860657664 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_1_3 : certified 183983305177749 175597910691840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_1_4 : certified 5335515850154721 5092346361682944 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_1 : certified 7543700241 6951619584 [29, 43] := branch (takeCase row_1_1_5_1_1 (takeCase row_1_1_5_1_2 (takeCase row_1_1_5_1_3 (takeCase row_1_1_5_1_4 (capEnd (by decide))))))

private lemma row_1_1_5_2_1 : certified 5031648060747 4805307037440 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2_2 : certified 145917793761663 139514080987008 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2_3 : certified 4231616019088227 4046068525524480 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_2 : certified 173505105543 160176901248 [29, 43] := branch (takeCase row_1_1_5_2_1 (takeCase row_1_1_5_2_2 (takeCase row_1_1_5_2_3 (capEnd (by decide)))))

private lemma row_1_1_5_3_1 : certified 115727905397181 110530751385600 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3_2 : certified 3356109256518249 3209076148561920 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 3990617427489 3684358379520 [29, 43] := branch (takeCase row_1_1_5_3_1 (takeCase row_1_1_5_3_2 (capEnd (by decide))))

private lemma row_1_1_5_4_1 : certified 2661741824135163 2542215971393280 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_4 : certified 91784200832247 84740532379776 [29, 43] := branch (takeCase row_1_1_5_4_1 (capEnd (by decide)))

private lemma row_1_1_5 : certified 327986967 289650816 [23, 29, 43] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase row_1_1_5_4 (capEnd (by decide))))))

private lemma row_1_1_6_1_1 : certified 3719044218813 3545326126080 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 398212640696759 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_6_1_2 : certified 107852282345577 102932635193856 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 23588145265750243 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_1_3 : certified 3127716188021733 2985164598159360 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_1 : certified 128242904097 118177537536 [29, 43] := branch (takeCase row_1_1_6_1_1 (takeCase row_1_1_6_1_2 (takeCase row_1_1_6_1_3 (capEnd (by decide)))))

private lemma row_1_1_6_2_1 : certified 85538017032699 81690222821760 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2_2 : certified 2480602493948271 2371739469258432 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_2 : certified 2949586794231 2723007427392 [29, 43] := branch (takeCase row_1_1_6_2_1 (takeCase row_1_1_6_2_2 (capEnd (by decide))))

private lemma row_1_1_6_3_1 : certified 1967374391752077 1879022846822400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_3 : certified 67840496267313 62634094894080 [29, 43] := branch (takeCase row_1_1_6_3_1 (capEnd (by decide)))

private lemma row_1_1_6 : certified 5575778439 4924064064 [23, 29, 43] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase row_1_1_6_3 (capEnd (by decide)))))

private lemma row_1_1_7_1_1 : certified 63223751719821 60270544281600 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_1_1_7_1_2 : certified 1833488799874809 1749854802309120 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7_1 : certified 2180129369649 2009018142720 [29, 43] := branch (takeCase row_1_1_7_1_1 (takeCase row_1_1_7_1_2 (capEnd (by decide))))

private lemma row_1_1_7_2_1 : certified 1454146289555883 1388733791155200 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7_2 : certified 50142975501927 46291126371840 [29, 43] := branch (takeCase row_1_1_7_2_1 (capEnd (by decide)))

private lemma row_1_1_7 : certified 94788233463 83709089280 [23, 29, 43] := branch (takeCase row_1_1_7_1 (takeCase row_1_1_7_2 (capEnd (by decide))))

private lemma row_1_1_8_1_1 : certified 1074803779236957 1024599252925440 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_8_1 : certified 37062199284033 34153308430848 [29, 43] := branch (takeCase row_1_1_8_1_1 (capEnd (by decide)))

private lemma row_1_1_8 : certified 1611399968871 1423054517952 [23, 29, 43] := branch (takeCase row_1_1_8_1 (capEnd (by decide)))

private lemma row_1_1 : certified 231 192 [17, 23, 29, 43] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (capEnd (by decide))))))))))

private lemma row_1_2_1_1_1 : certified 28812399 27578880 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))))

private lemma row_1_2_1_1_2 : certified 835559571 800706816 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_1_3 : certified 24231227559 23221416960 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_1_4 : certified 702705599211 673422011136 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_1_5 : certified 20378462377119 19529239242240 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_1_6 : certified 590975408936451 566347938944256 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_1 : certified 993531 919296 [29, 43] := branch (takeCase row_1_2_1_1_1 (takeCase row_1_2_1_1_2 (takeCase row_1_2_1_1_3 (takeCase row_1_2_1_1_4 (takeCase row_1_2_1_1_5 (takeCase row_1_2_1_1_6 (capEnd (by decide))))))))

private lemma row_1_2_1_2_1 : certified 662685177 635463360 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2_2 : certified 19217870133 18449619552 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2_3 : certified 557318233857 535060149120 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_2_4 : certified 16162228781853 15516765506592 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_2_5 : certified 468704634673737 449986220873280 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_2 : certified 22851213 21182112 [29, 43] := branch (takeCase row_1_2_1_2_1 (takeCase row_1_2_1_2_2 (takeCase row_1_2_1_2_3 (takeCase row_1_2_1_2_4 (takeCase row_1_2_1_2_5 (capEnd (by decide)))))))

private lemma row_1_2_1_3_1 : certified 15241759071 14616806400 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3_2 : certified 442011013059 424374612480 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3_3 : certified 12818319378711 12307350988800 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_3_4 : certified 371731261982619 356913665902080 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_3_5 : certified 10780206597495951 10350496798387200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_3 : certified 525577899 487226880 [29, 43] := branch (takeCase row_1_2_1_3_1 (takeCase row_1_2_1_3_2 (takeCase row_1_2_1_3_3 (takeCase row_1_2_1_3_4 (takeCase row_1_2_1_3_5 (capEnd (by decide)))))))

private lemma row_1_2_1_4_1 : certified 350560458633 336187696320 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4_2 : certified 10166253300357 9760649449824 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4_3 : certified 294821345710353 283070040301440 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_4_4 : certified 8549819025600237 8209042374998304 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_4 : certified 12088291677 11206256544 [29, 43] := branch (takeCase row_1_2_1_4_1 (takeCase row_1_2_1_4_2 (takeCase row_1_2_1_4_3 (takeCase row_1_2_1_4_4 (capEnd (by decide))))))

private lemma row_1_2_1_5_1 : certified 8062890548559 7732318164480 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5_2 : certified 233823825908211 224494970708736 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5_3 : certified 6780890951338119 6510611894492160 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_5 : certified 278030708571 257743938816 [29, 43] := branch (takeCase row_1_2_1_5_1 (takeCase row_1_2_1_5_2 (takeCase row_1_2_1_5_3 (capEnd (by decide)))))

private lemma row_1_2_1_6_1 : certified 185446482616857 177843318932160 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_6_2 : certified 5377947995888853 5163384359663712 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_6 : certified 6394706297133 5928110631072 [29, 43] := branch (takeCase row_1_2_1_6_1 (takeCase row_1_2_1_6_2 (capEnd (by decide))))

private lemma row_1_2_1_7_1 : certified 4265269100187711 4090396336588800 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_7 : certified 147078244834059 136346544552960 [29, 43] := branch (takeCase row_1_2_1_7_1 (capEnd (by decide)))

private lemma row_1_2_1 : certified 43197 38304 [23, 29, 43] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase row_1_2_1_7 (capEnd (by decide)))))))))

private lemma row_1_2_2_1_1 : certified 489810783 470373120 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_2_1_2 : certified 14204512707 13656499584 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_1_3 : certified 411930868503 396054167040 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_1_4 : certified 11945995186587 11485586523264 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_1_5 : certified 346433860411023 333082024853760 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_1_6 : certified 10046581951919667 9659378736438144 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_1 : certified 16890027 15679104 [29, 43] := branch (takeCase row_1_2_2_1_1 (takeCase row_1_2_2_1_2 (takeCase row_1_2_2_1_3 (takeCase row_1_2_2_1_4 (takeCase row_1_2_2_1_5 (takeCase row_1_2_2_1_6 (capEnd (by decide))))))))

private lemma row_1_2_2_2_1 : certified 11265648009 10838180640 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2_2 : certified 326703792261 314668511248 [43] := branch (takeCase (fun _ => quick 77 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 77 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2_3 : certified 9474409975569 9125748098880 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_2_4 : certified 274757889291501 264647056140208 [43] := branch (takeCase (fun _ => quick 77 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_2_5 : certified 7967978789453529 7674764989338720 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_2 : certified 388470621 361272688 [29, 43] := branch (takeCase row_1_2_2_2_1 (takeCase row_1_2_2_2_2 (takeCase row_1_2_2_2_3 (takeCase row_1_2_2_2_4 (takeCase row_1_2_2_2_5 (capEnd (by decide)))))))

private lemma row_1_2_2_3_1 : certified 259109904207 249297753600 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3_2 : certified 7514187222003 7237944779520 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3_3 : certified 217911429438087 209908708531200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3_4 : certified 6319431453704523 6087360857329920 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_3 : certified 8934824283 8309925120 [29, 43] := branch (takeCase row_1_2_2_3_1 (takeCase row_1_2_2_3_2 (takeCase row_1_2_2_3_3 (takeCase row_1_2_2_3_4 (capEnd (by decide))))))

private lemma row_1_2_2_4_1 : certified 5959527796761 5733867931680 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_4_2 : certified 172826306106069 166473298949776 [43] := branch (takeCase (fun _ => quick 77 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4_3 : certified 5011962877076001 4827916798474560 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_4 : certified 205500958509 191128931056 [29, 43] := branch (takeCase row_1_2_2_4_1 (takeCase row_1_2_2_4_2 (takeCase row_1_2_2_4_3 (capEnd (by decide)))))

private lemma row_1_2_2_5_1 : certified 137069139325503 131878982027520 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5_2 : certified 3975005040439587 3828886444865664 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 4726522045707 4395966067584 [29, 43] := branch (takeCase row_1_2_2_5_1 (takeCase row_1_2_2_5_2 (capEnd (by decide))))

private lemma row_1_2_2_6_1 : certified 3152590204486569 3033216606231840 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_6 : certified 108710007051261 101107220207728 [29, 43] := branch (takeCase row_1_2_2_6_1 (capEnd (by decide)))

private lemma row_1_2_2 : certified 734349 653296 [23, 29, 43] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase row_1_2_2_6 (capEnd (by decide))))))))

private lemma row_1_2_3_1_1 : certified 8326783311 7997875200 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_1_2 : certified 241476716019 232204976640 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_1_3 : certified 7002824764551 6734210918400 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_1_4 : certified 203081918171979 195292383229440 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_1_5 : certified 5889375626987391 5663479380249600 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_1 : certified 287130459 266595840 [29, 43] := branch (takeCase row_1_2_3_1_1 (takeCase row_1_2_3_1_2 (takeCase row_1_2_3_1_3 (takeCase row_1_2_3_1_4 (takeCase row_1_2_3_1_5 (capEnd (by decide)))))))

private lemma row_1_2_3_2_1 : certified 191516016153 184284374400 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2_2 : certified 5553964468437 5350389670080 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2_3 : certified 161064969584673 155167443244800 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2_4 : certified 4670884117955517 4499861996911680 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_2 : certified 6604000557 6142812480 [29, 43] := branch (takeCase row_1_2_3_2_1 (takeCase row_1_2_3_2_2 (takeCase row_1_2_3_2_3 (takeCase row_1_2_3_2_4 (capEnd (by decide))))))

private lemma row_1_2_3_3_1 : certified 4404868371519 4238873856000 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3_2 : certified 127741182774051 123068637619200 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3_3 : certified 3704494300447479 3569131786752000 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_3 : certified 151892012811 141295795200 [29, 43] := branch (takeCase row_1_2_3_3_1 (takeCase row_1_2_3_3_2 (takeCase row_1_2_3_3_3 (capEnd (by decide)))))

private lemma row_1_2_3_4_1 : certified 101311972544937 97494431932800 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4_2 : certified 2938047203803173 2830588340448960 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 3493516294653 3249814397760 [29, 43] := branch (takeCase row_1_2_3_4_1 (takeCase row_1_2_3_4_2 (capEnd (by decide))))

private lemma row_1_2_3_5_1 : certified 2330175368533551 2242372267699200 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_5 : certified 80350874777019 74745742256640 [29, 43] := branch (takeCase row_1_2_3_5_1 (capEnd (by decide)))

private lemma row_1_2_3 : certified 12483933 11108160 [23, 29, 43] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase row_1_2_3_5 (capEnd (by decide)))))))

private lemma row_1_2_4_1_1 : certified 141555316287 135965410560 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_4_1_2 : certified 4105104172323 3947529086592 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_1_3 : certified 119048020997367 114482875691520 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_1_4 : certified 3452392608923643 3320007927234432 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_1 : certified 4881217803 4532180352 [29, 43] := branch (takeCase row_1_2_4_1_1 (takeCase row_1_2_4_1_2 (takeCase row_1_2_4_1_3 (takeCase row_1_2_4_1_4 (capEnd (by decide))))))

private lemma row_1_2_4_2_1 : certified 3255772274601 3132869668320 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2_2 : certified 94417395963429 90957649370224 [43] := branch (takeCase (fun _ => quick 77 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2_3 : certified 2738104482939441 2637876260725440 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 112268009469 104428988944 [29, 43] := branch (takeCase row_1_2_4_2_1 (takeCase row_1_2_4_2_2 (takeCase row_1_2_4_2_3 (capEnd (by decide)))))

private lemma row_1_2_4_3_1 : certified 74882762315823 72061667596800 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3_2 : certified 2171600107158867 2092190415893760 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_3 : certified 2582164217787 2402055586560 [29, 43] := branch (takeCase row_1_2_4_3_1 (takeCase row_1_2_4_3_2 (capEnd (by decide))))

private lemma row_1_2_4_4_1 : certified 1722303533263929 1657424019951840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_4 : certified 59389777009101 55247467331728 [29, 43] := branch (takeCase row_1_2_4_4_1 (capEnd (by decide)))

private lemma row_1_2_4 : certified 212226861 188840848 [23, 29, 43] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase row_1_2_4_4 (capEnd (by decide))))))

private lemma row_1_2_5_1_1 : certified 2406440376879 2311413511680 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_5_1_2 : certified 69786770929491 67108038955776 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_1_3 : certified 2023816356955239 1946210176834560 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_1 : certified 82980702651 77047117056 [29, 43] := branch (takeCase row_1_2_5_1_1 (takeCase row_1_2_5_1_2 (takeCase row_1_2_5_1_3 (capEnd (by decide)))))

private lemma row_1_2_5_2_1 : certified 55348128668217 53258819664960 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2_2 : certified 1605095731378293 1546281064272672 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_2 : certified 1908556160973 1775293988832 [29, 43] := branch (takeCase row_1_2_5_2_1 (takeCase row_1_2_5_2_2 (capEnd (by decide))))

private lemma row_1_2_5_3_1 : certified 1273006959368991 1225049161190400 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_3 : certified 43896791702379 40834972039680 [29, 43] := branch (takeCase row_1_2_5_3_1 (capEnd (by decide)))

private lemma row_1_2_5 : certified 3607856637 3210296544 [23, 29, 43] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase row_1_2_5_3 (capEnd (by decide)))))

private lemma row_1_2_6_1_1 : certified 40909486406943 39294031230720 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_6_1_2 : certified 1186375105801347 1140836706731904 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6_1 : certified 1410671945067 1309801041024 [29, 43] := branch (takeCase row_1_2_6_1_1 (takeCase row_1_2_6_1_2 (capEnd (by decide))))

private lemma row_1_2_6_2_1 : certified 940918187359689 905399969607840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6_2 : certified 32445454736541 30179998986928 [29, 43] := branch (takeCase row_1_2_6_2_1 (capEnd (by decide)))

private lemma row_1_2_6 : certified 61333562829 54575043376 [23, 29, 43] := branch (takeCase row_1_2_6_1 (takeCase row_1_2_6_2 (capEnd (by decide))))

private lemma row_1_2_7_1_1 : certified 695461268918031 667998532454400 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_2_7_1 : certified 23981423066139 22266617748480 [29, 43] := branch (takeCase row_1_2_7_1_1 (capEnd (by decide)))

private lemma row_1_2_7 : certified 1042670568093 927775739520 [23, 29, 43] := branch (takeCase row_1_2_7_1 (capEnd (by decide)))

private lemma row_1_2 : certified 2541 2128 [17, 23, 29, 43] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (capEnd (by decide)))))))))

private lemma row_1_3_1_1_1 : certified 316936389 303575040 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 164659924063 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 205031957063767 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_1_2 : certified 9191155281 8813795328 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1085876780459 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 2135474315405315 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_1_3 : certified 266543503149 255610183680 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 42288939932263 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_1_4 : certified 7729761591321 7412705445888 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 4064336465522003 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_1_5 : certified 224163086148309 214968468049920 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 33082271772778543 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_1_6 : certified 6500729498300961 6234085583566848 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_1 : certified 10928841 10119168 [29, 43] := branch (takeCase row_1_3_1_1_1 (takeCase row_1_3_1_1_2 (takeCase row_1_3_1_1_3 (takeCase row_1_3_1_1_4 (takeCase row_1_3_1_1_5 (takeCase row_1_3_1_1_6 (capEnd (by decide))))))))

private lemma row_1_3_1_2_1 : certified 7289536947 6994874880 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2_2 : certified 211396571463 203084534016 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2_3 : certified 6130500572427 5889684648960 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2_4 : certified 177784516600383 170801087982336 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_2_5 : certified 5155750981411107 4953231784650240 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_2 : certified 251363343 233162496 [29, 43] := branch (takeCase row_1_3_1_2_1 (takeCase row_1_3_1_2_2 (takeCase row_1_3_1_2_3 (takeCase row_1_3_1_2_4 (takeCase row_1_3_1_2_5 (capEnd (by decide)))))))

private lemma row_1_3_1_3_1 : certified 167659349781 160894771200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 47689751570287 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3_2 : certified 4862121143649 4671311523840 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 737989566097403 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3_3 : certified 141001513165821 135473397350400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 65954590003830007 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3_4 : certified 4089043881808809 3928733886320640 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_3 : certified 5781356889 5363159040 [29, 43] := branch (takeCase row_1_3_1_3_1 (takeCase row_1_3_1_3_2 (takeCase row_1_3_1_3_3 (takeCase row_1_3_1_3_4 (capEnd (by decide))))))

private lemma row_1_3_1_4_1 : certified 3856165044963 3700592386560 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 565951426701929 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4_2 : certified 111828786303927 107440532289792 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 62000962887318205 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4_3 : certified 3243034802813883 3115898789483520 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_4 : certified 132971208447 123353079552 [29, 43] := branch (takeCase row_1_3_1_4_1 (takeCase row_1_3_1_4_2 (takeCase row_1_3_1_4_3 (capEnd (by decide)))))

private lemma row_1_3_1_5_1 : certified 88691796034149 85113637539840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5_2 : certified 2572062084990321 2471132609906688 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 3058337794281 2837121251328 [29, 43] := branch (takeCase row_1_3_1_5_1 (takeCase row_1_3_1_5_2 (capEnd (by decide))))

private lemma row_1_3_1_6_1 : certified 2039911308785427 1957613676065280 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_6 : certified 70341769268463 65253789202176 [29, 43] := branch (takeCase row_1_3_1_6_1 (capEnd (by decide)))

private lemma row_1_3_1 : certified 475167 421632 [23, 29, 43] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase row_1_3_1_6 (capEnd (by decide))))))))

private lemma row_1_3_2_1_1 : certified 5387918613 5177640960 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1736818527599 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 5576103815348711 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_1_2 : certified 156249639777 150324175872 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 81196416474619 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_1_3 : certified 4531239553533 4359573688320 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1142586689362679 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_1_4 : certified 131405947052457 126427809549312 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21073456252391203 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_1_5 : certified 3810772464521253 3666406649518080 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_1 : certified 185790297 172588032 [29, 43] := branch (takeCase row_1_3_2_1_1 (takeCase row_1_3_2_1_2 (takeCase row_1_3_2_1_3 (takeCase row_1_3_2_1_4 (takeCase row_1_3_2_1_5 (capEnd (by decide)))))))

private lemma row_1_3_2_2_1 : certified 123922128099 119301477120 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2_2 : certified 3593741714871 3463719552384 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2_3 : certified 104218509731259 100451843735040 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2_4 : certified 3022336782206511 2913107445032064 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_2 : certified 4273176831 3976715904 [29, 43] := branch (takeCase row_1_3_2_2_1 (takeCase row_1_3_2_2_2 (takeCase row_1_3_2_2_3 (takeCase row_1_3_2_2_4 (capEnd (by decide))))))

private lemma row_1_3_2_3_1 : certified 2850208946277 2744149708800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 193910410096511 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3_2 : certified 82656059442033 79671813212160 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 36271889799879499 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3_3 : certified 2397025723818957 2310574054809600 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_3 : certified 98283067113 91471656960 [29, 43] := branch (takeCase row_1_3_2_3_1 (takeCase row_1_3_2_3_2 (takeCase row_1_3_2_3_3 (capEnd (by decide)))))

private lemma row_1_3_2_4_1 : certified 65554805764371 63115659037440 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21667063193176537 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4_2 : certified 1901089367166759 1832457967387008 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 2260510543599 2103855301248 [29, 43] := branch (takeCase row_1_3_2_4_1 (takeCase row_1_3_2_4_2 (capEnd (by decide))))

private lemma row_1_3_2_5_1 : certified 1507760532580533 1451660373596160 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_5 : certified 51991742502777 48388679119872 [29, 43] := branch (takeCase row_1_3_2_5_1 (capEnd (by decide)))

private lemma row_1_3_2 : certified 8077839 7191168 [23, 29, 43] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase row_1_3_2_5 (capEnd (by decide)))))))

private lemma row_1_3_3_1_1 : certified 91594616421 88036761600 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_3_1_2 : certified 2656243876209 2556000645120 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_1_3 : certified 77031072410061 74126953267200 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_1_4 : certified 2233901099891769 2149684579307520 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_1 : certified 3158435049 2934558720 [29, 43] := branch (takeCase row_1_3_3_1_1 (takeCase row_1_3_3_1_2 (takeCase row_1_3_3_1_3 (takeCase row_1_3_3_1_4 (capEnd (by decide))))))

private lemma row_1_3_3_2_1 : certified 2106676177683 2028513715200 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2_2 : certified 61093609152807 58894514864640 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2_3 : certified 1771714665431403 1708008548198400 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 72644006127 67617123840 [29, 43] := branch (takeCase row_1_3_3_2_1 (takeCase row_1_3_3_2_2 (takeCase row_1_3_3_2_3 (capEnd (by decide)))))

private lemma row_1_3_3_3_1 : certified 48453552086709 46659483648000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3_2 : certified 1405153010514561 1354680341913600 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_3 : certified 1670812140921 1555316121600 [29, 43] := branch (takeCase row_1_3_3_3_1 (takeCase row_1_3_3_3_2 (capEnd (by decide))))

private lemma row_1_3_3_4_1 : certified 1114431697994307 1073171792102400 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_4 : certified 38428679241183 35772393070080 [29, 43] := branch (takeCase row_1_3_3_4_1 (capEnd (by decide)))

private lemma row_1_3_3 : certified 137323263 122273280 [23, 29, 43] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase row_1_3_3_4 (capEnd (by decide))))))

private lemma row_1_3_4_1_1 : certified 1557108479157 1496641812480 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 500291601551 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_4_1_2 : certified 45156145895553 43452500622336 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 3817704515324827 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_1_3 : certified 1309528230971037 1260172406108160 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_1 : certified 53693395833 49888060416 [29, 43] := branch (takeCase row_1_3_4_1_1 (takeCase row_1_3_4_1_2 (takeCase row_1_3_4_1_3 (capEnd (by decide)))))

private lemma row_1_3_4_2_1 : certified 35813495020611 34485121762560 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2_2 : certified 1038591355597719 1001218035172992 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_2 : certified 1234948104159 1149504058752 [29, 43] := branch (takeCase row_1_3_4_2_1 (takeCase row_1_3_4_2_2 (capEnd (by decide))))

private lemma row_1_3_4_3_1 : certified 823710385474053 793220160614400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_3 : certified 28403806395657 26440672020480 [29, 43] := branch (takeCase row_1_3_4_3_1 (capEnd (by decide)))

private lemma row_1_3_4 : certified 2334495471 2078669184 [23, 29, 43] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase row_1_3_4_3 (capEnd (by decide)))))

private lemma row_1_3_5_1_1 : certified 26470844145669 25442927677440 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_5_1_2 : certified 767654480224401 738693000235008 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_1 : certified 912787729161 848097589248 [29, 43] := branch (takeCase row_1_3_5_1_1 (takeCase row_1_3_5_1_2 (capEnd (by decide))))

private lemma row_1_3_5_2_1 : certified 608829415350387 586247458567680 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_2 : certified 20994117770703 19541581952256 [29, 43] := branch (takeCase row_1_3_5_2_1 (capEnd (by decide)))

private lemma row_1_3_5 : certified 39686423007 35337399552 [23, 29, 43] := branch (takeCase row_1_3_5_1 (takeCase row_1_3_5_2 (capEnd (by decide))))

private lemma row_1_3_6_1_1 : certified 450004350476373 432529787381760 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6_1 : certified 15517391395737 14417659579392 [29, 43] := branch (takeCase row_1_3_6_1_1 (capEnd (by decide)))

private lemma row_1_3_6_2_1 : certified 10350100060956579 9966207184254720 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6_2 : certified 356900002101951 332206906141824 [29, 43] := branch (takeCase row_1_3_6_2_1 (capEnd (by decide)))

private lemma row_1_3_6 : certified 674669191119 600735815808 [23, 29, 43] := branch (takeCase row_1_3_6_1 (takeCase row_1_3_6_2 (capEnd (by decide))))

private lemma row_1_3_7_1_1 : certified 7650073958098341 7353006402355200 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_3_7_1 : certified 263795653727529 245100213411840 [29, 43] := branch (takeCase row_1_3_7_1_1 (capEnd (by decide)))

private lemma row_1_3_7 : certified 11469376249023 10212508892160 [23, 29, 43] := branch (takeCase row_1_3_7_1 (capEnd (by decide)))

private lemma row_1_3 : certified 27951 23424 [17, 23, 29, 43] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (capEnd (by decide)))))))))

private lemma row_1_4_1_1_1 : certified 3486300279 3339532800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 277204570493 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 584390680889957 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_1_2 : certified 101102708091 96957768960 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 36532720068577 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 60373197286753513 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_1_3 : certified 2931978534639 2811886617600 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1443896765543573 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_1_4 : certified 85027377504531 81544823228160 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 51223616662852057 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_1_5 : certified 2465793947631399 2364799984934400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_1 : certified 120217251 111317760 [29, 43] := branch (takeCase row_1_4_1_1_1 (takeCase row_1_4_1_1_2 (takeCase row_1_4_1_1_3 (takeCase row_1_4_1_1_4 (takeCase row_1_4_1_1_5 (capEnd (by decide)))))))

private lemma row_1_4_1_2_1 : certified 80184906417 76948401600 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2_2 : certified 2325362286093 2234068593120 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2_3 : certified 67435506296697 64790554147200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2_4 : certified 1955629682604213 1878928635215520 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_2 : certified 2764996773 2564946720 [29, 43] := branch (takeCase row_1_4_1_2_1 (takeCase row_1_4_1_2_2 (takeCase row_1_4_1_2_3 (takeCase row_1_4_1_2_4 (capEnd (by decide))))))

private lemma row_1_4_1_3_1 : certified 1844252847591 1769952384000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 830836715295917 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3_2 : certified 53483332580139 51387617548800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 19371804060817873 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3_3 : certified 1551016644824031 1490299907328000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_3 : certified 63594925779 58998412800 [29, 43] := branch (takeCase row_1_4_1_3_1 (takeCase row_1_4_1_3_2 (takeCase row_1_4_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_4_1 : certified 42417815494593 40709043979200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 17508098748957979 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4_2 : certified 1230116649343197 1181919243529440 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 1462683292917 1356968132640 [29, 43] := branch (takeCase row_1_4_1_4_1 (takeCase row_1_4_1_4_2 (capEnd (by decide))))

private lemma row_1_4_1_5_1 : certified 975609756375639 936308150668800 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_5 : certified 33641715737091 31210271688960 [29, 43] := branch (takeCase row_1_4_1_5_1 (capEnd (by decide)))

private lemma row_1_4_1 : certified 5226837 4638240 [23, 29, 43] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase row_1_4_1_5 (capEnd (by decide)))))))

private lemma row_1_4_2_1_1 : certified 59267104743 56957587200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 9044405670829 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 4210850675257621 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_2_1_2 : certified 1718746037547 1653668615040 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 861473015607761 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_1_3 : certified 49843635088863 47958288422400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1035867374233669 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_1_4 : certified 1445465417577027 1390792262835840 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_1 : certified 2043693267 1898586240 [29, 43] := branch (takeCase row_1_4_2_1_1 (takeCase row_1_4_2_1_2 (takeCase row_1_4_2_1_3 (takeCase row_1_4_2_1_4 (capEnd (by decide))))))

private lemma row_1_4_2_2_1 : certified 1363143409089 1312397738400 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2_2 : certified 39531158863581 38103281004880 [43] := branch (takeCase (fun _ => quick 77 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2_3 : certified 1146403607043849 1105038895732800 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_2 : certified 47004945141 43746591280 [29, 43] := branch (takeCase row_1_4_2_2_1 (takeCase row_1_4_2_2_2 (takeCase row_1_4_2_2_3 (capEnd (by decide)))))

private lemma row_1_4_2_3_1 : certified 31352298409047 30187521216000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 3556334173076701 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3_2 : certified 909216653862363 876444365971200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_3 : certified 1081113738243 1006250707200 [29, 43] := branch (takeCase row_1_4_2_3_1 (takeCase row_1_4_2_3_2 (capEnd (by decide))))

private lemma row_1_4_2_4_1 : certified 721102863408081 694315361200800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_4 : certified 24865615979589 23143845373360 [29, 43] := branch (takeCase row_1_4_2_4_1 (capEnd (by decide)))

private lemma row_1_4_2 : certified 88856229 79107760 [23, 29, 43] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase row_1_4_2_4 (capEnd (by decide))))))

private lemma row_1_4_3_1_1 : certified 1007540780631 968464512000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_3_1_2 : certified 29218682638299 28117752998400 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_1_3 : certified 847341796510671 815447119104000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_1 : certified 34742785539 32282150400 [29, 43] := branch (takeCase row_1_4_3_1_1 (takeCase row_1_4_3_1_2 (takeCase row_1_4_3_1_3 (capEnd (by decide)))))

private lemma row_1_4_3_2_1 : certified 23173437954513 22315036464000 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2_2 : certified 672029700680877 647879892004800 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_2 : certified 799084067397 743834548800 [29, 43] := branch (takeCase row_1_4_3_2_1 (takeCase row_1_4_3_2_2 (capEnd (by decide))))

private lemma row_1_4_3_3_1 : certified 532989072953799 513286191360000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_3 : certified 18378933550131 17109539712000 [29, 43] := branch (takeCase row_1_4_3_3_1 (capEnd (by decide)))

private lemma row_1_4_3 : certified 1510555893 1345089600 [23, 29, 43] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase row_1_4_3_3 (capEnd (by decide)))))

private lemma row_1_4_4_1_1 : certified 17128193270727 16464082233600 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 8053497099848461 (by decide)) (capEnd (by decide))))

private lemma row_1_4_4_1_2 : certified 496717604851083 478007187515520 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_1 : certified 590627354163 548802741120 [29, 43] := branch (takeCase row_1_4_4_1_1 (takeCase row_1_4_4_1_2 (capEnd (by decide))))

private lemma row_1_4_4_2_1 : certified 393948445226721 379359894799200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_2_2 : certified 11424504911574909 11014082279003440 [43] := branch (takeCase (fun _ => quick 77 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_2 : certified 13584429145749 12645329826640 [29, 43] := branch (takeCase row_1_4_4_2_1 (takeCase row_1_4_4_2_2 (capEnd (by decide))))

private lemma row_1_4_4_3_1 : certified 9060814240214583 8725963583808000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_3 : certified 312441870352227 290865452793600 [29, 43] := branch (takeCase row_1_4_4_3_1 (capEnd (by decide)))

private lemma row_1_4_4 : certified 25679450181 22866780880 [23, 29, 43] := branch (takeCase row_1_4_4_1 (takeCase row_1_4_4_2 (takeCase row_1_4_4_3 (capEnd (by decide)))))

private lemma row_1_4_5_1_1 : certified 291179285602359 279889583500800 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5_1_2 : certified 8444199282468411 8126127574306560 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5_1 : certified 10040665020771 9329652783360 [29, 43] := branch (takeCase row_1_4_5_1_1 (takeCase row_1_4_5_1_2 (capEnd (by decide))))

private lemma row_1_4_5_2_1 : certified 6697123568854257 6449122486497600 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5_2 : certified 230935295477733 214970749549920 [29, 43] := branch (takeCase row_1_4_5_2_1 (capEnd (by decide)))

private lemma row_1_4_5 : certified 436550653077 388735532640 [23, 29, 43] := branch (takeCase row_1_4_5_1 (takeCase row_1_4_5_2 (capEnd (by decide))))

private lemma row_1_4_6_1_1 : certified 4950047855240103 4758123105043200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_6_1 : certified 170691305353107 158604103501440 [29, 43] := branch (takeCase row_1_4_6_1_1 (capEnd (by decide)))

private lemma row_1_4_6 : certified 7421361102309 6608504312560 [23, 29, 43] := branch (takeCase row_1_4_6_1 (capEnd (by decide)))

private lemma row_1_4 : certified 307461 257680 [17, 23, 29, 43] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (capEnd (by decide))))))))

private lemma row_1_5_1_1_1 : certified 38349303069 36735068160 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_5_1_1_2 : certified 1112129789001 1066541478912 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_1_3 : certified 32251763881029 30930927390720 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_1_4 : certified 935301152549841 896998118833152 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_1 : certified 1322389761 1224502272 [29, 43] := branch (takeCase row_1_5_1_1_1 (takeCase row_1_5_1_1_2 (takeCase row_1_5_1_1_3 (takeCase row_1_5_1_1_4 (capEnd (by decide))))))

private lemma row_1_5_1_2_1 : certified 882033970587 846437195520 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2_2 : certified 25578985147023 24574893243264 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2_3 : certified 741790569263667 712700118627840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_2 : certified 30414964503 28214573184 [29, 43] := branch (takeCase row_1_5_1_2_1 (takeCase row_1_5_1_2_2 (takeCase row_1_5_1_2_3 (capEnd (by decide)))))

private lemma row_1_5_1_3_1 : certified 20286781323501 19469586124800 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3_2 : certified 588316658381529 565266983823360 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_3 : certified 699544183569 648986204160 [29, 43] := branch (takeCase row_1_5_1_3_1 (takeCase row_1_5_1_3_2 (capEnd (by decide))))

private lemma row_1_5_1_4_1 : certified 466595970440523 447802011498240 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_4 : certified 16089516222087 14926733716608 [29, 43] := branch (takeCase row_1_5_1_4_1 (capEnd (by decide)))

private lemma row_1_5_1_5_1 : certified 10731707320132029 10299447795087360 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_5 : certified 370058873108001 343314926502912 [29, 43] := branch (takeCase row_1_5_1_5_1 (capEnd (by decide)))

private lemma row_1_5_1 : certified 57495207 51020928 [23, 29, 43] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase row_1_5_1_4 (takeCase row_1_5_1_5 (capEnd (by decide)))))))

private lemma row_1_5_2_1_1 : certified 651938152173 626536995840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_2_1_2 : certified 18906206413017 18190457445888 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_1_3 : certified 548279985977493 527544150497280 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_1 : certified 22480625937 20884566528 [29, 43] := branch (takeCase row_1_5_2_1_1 (takeCase row_1_5_2_1_2 (takeCase row_1_5_2_1_3 (capEnd (by decide)))))

private lemma row_1_5_2_2_1 : certified 14994577499979 14436456612480 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2_2 : certified 434842747499391 419138456982336 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_2 : certified 517054396551 481215220416 [29, 43] := branch (takeCase row_1_5_2_2_1 (takeCase row_1_5_2_2_2 (capEnd (by decide))))

private lemma row_1_5_2_3_1 : certified 344875282499517 332064607795200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_3_2 : certified 10001383192485993 9640942446320640 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_3 : certified 11892251120673 11068820259840 [29, 43] := branch (takeCase row_1_5_2_3_1 (takeCase row_1_5_2_3_2 (capEnd (by decide))))

private lemma row_1_5_2_4_1 : certified 7932131497488891 7637512084997760 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_4 : certified 273521775775479 254583736166592 [29, 43] := branch (takeCase row_1_5_2_4_1 (capEnd (by decide)))

private lemma row_1_5_2 : certified 977418519 870190272 [23, 29, 43] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase row_1_5_2_3 (takeCase row_1_5_2_4 (capEnd (by decide))))))

private lemma row_1_5_3_1_1 : certified 11082948586941 10653169766400 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_5_3_1_2 : certified 321405509021289 309297028884480 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_1_3 : certified 9320759761617381 8969968943308800 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_1 : certified 382170640929 355105658880 [29, 43] := branch (takeCase row_1_5_3_1_1 (takeCase row_1_5_3_1_2 (takeCase row_1_5_3_1_3 (capEnd (by decide)))))

private lemma row_1_5_3_2_1 : certified 254907817499643 245466786700800 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_1_5_3_2_2 : certified 7392326707489647 7126719040546560 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_2 : certified 8789924741367 8182226223360 [29, 43] := branch (takeCase row_1_5_3_2_1 (takeCase row_1_5_3_2_2 (capEnd (by decide))))

private lemma row_1_5_3_3_1 : certified 5862879802491789 5646179976192000 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_3 : certified 202168269051441 188205999206400 [29, 43] := branch (takeCase row_1_5_3_3_1 (capEnd (by decide)))

private lemma row_1_5_3 : certified 16616114823 14796069120 [23, 29, 43] := branch (takeCase row_1_5_3_1 (takeCase row_1_5_3_2 (takeCase row_1_5_3_3 (capEnd (by decide)))))

private lemma row_1_5_4_1_1 : certified 188410125977997 181105926865920 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_4_1_2 : certified 5463893653361913 5258108743340544 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4_1 : certified 6496900895793 6036864228864 [29, 43] := branch (takeCase row_1_5_4_1_1 (takeCase row_1_5_4_1_2 (capEnd (by decide))))

private lemma row_1_5_4_2_1 : certified 4333432897493931 4172982398202240 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4_2 : certified 149428720603239 139099413273408 [29, 43] := branch (takeCase row_1_5_4_2_1 (capEnd (by decide)))

private lemma row_1_5_4 : certified 282473951991 251536009536 [23, 29, 43] := branch (takeCase row_1_5_4_1 (takeCase row_1_5_4_2 (capEnd (by decide))))

private lemma row_1_5_5_1_1 : certified 3202972141625949 3078802797557760 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_5_1 : certified 110447315228481 102626759918592 [29, 43] := branch (takeCase row_1_5_5_1_1 (capEnd (by decide)))

private lemma row_1_5_5 : certified 4802057183847 4276114996608 [23, 29, 43] := branch (takeCase row_1_5_5_1 (capEnd (by decide)))

private lemma row_1_5 : certified 3382071 2834496 [17, 23, 29, 43] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (capEnd (by decide)))))))

private lemma row_1_6_1_1_1 : certified 421842333759 404085957120 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))))

private lemma row_1_6_1_1_2 : certified 12233427679011 11731962288384 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_1_3 : certified 354769402691319 340240375895040 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_1_4 : certified 10288312678048251 9866984370488064 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_1 : certified 14546287371 13469531904 [29, 43] := branch (takeCase row_1_6_1_1_1 (takeCase row_1_6_1_1_2 (takeCase row_1_6_1_1_3 (takeCase row_1_6_1_1_4 (capEnd (by decide))))))

private lemma row_1_6_1_2_1 : certified 9702373676457 9310813928640 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (takeCase (fun _ => quick 903 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2_2 : certified 281368836617253 270323964394848 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_2_3 : certified 8159696261900337 7839705327914880 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_2 : certified 334564609533 310360464288 [29, 43] := branch (takeCase row_1_6_1_2_1 (takeCase row_1_6_1_2_2 (takeCase row_1_6_1_2_3 (capEnd (by decide)))))

private lemma row_1_6_1_3_1 : certified 223154594558511 214165557273600 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_3_2 : certified 6471483242196819 6217940012843520 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_3 : certified 7694986019259 7138851909120 [29, 43] := branch (takeCase row_1_6_1_3_1 (takeCase row_1_6_1_3_2 (capEnd (by decide))))

private lemma row_1_6_1_4_1 : certified 5132555674845753 4925824654207680 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_4 : certified 176984678442957 164194155140256 [29, 43] := branch (takeCase row_1_6_1_4_1 (capEnd (by decide)))

private lemma row_1_6_1 : certified 632447277 561230496 [23, 29, 43] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase row_1_6_1_3 (takeCase row_1_6_1_4 (capEnd (by decide))))))

private lemma row_1_6_2_1_1 : certified 7171319673903 6891910490880 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_1_2 : certified 207968270543187 200095134585216 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_1_3 : certified 6031079845752423 5802988633320960 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_1 : certified 247286885307 229730349696 [29, 43] := branch (takeCase row_1_6_2_1_1 (takeCase row_1_6_2_1_2 (takeCase row_1_6_2_1_3 (capEnd (by decide)))))

private lemma row_1_6_2_2_1 : certified 164940352499769 158801104227360 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (takeCase (fun _ => quick 903 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_2_2 : certified 4783270222493301 4610525392734352 [43] := branch (takeCase (fun _ => quick 3311 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_2 : certified 5687598362061 5293370140912 [29, 43] := branch (takeCase row_1_6_2_2_1 (takeCase row_1_6_2_2_2 (capEnd (by decide))))

private lemma row_1_6_2_3_1 : certified 3793628107494687 3652712560166400 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_3 : certified 130814762327403 121757085338880 [29, 43] := branch (takeCase row_1_6_2_3_1 (capEnd (by decide)))

private lemma row_1_6_2 : certified 10751603709 9572097904 [23, 29, 43] := branch (takeCase row_1_6_2_1 (takeCase row_1_6_2_2 (takeCase row_1_6_2_3 (capEnd (by decide)))))

private lemma row_1_6_3_1_1 : certified 121912434456351 117184927564800 [43] := branch (takeCase (fun _ => quick 41151 (by decide)) (takeCase (fun _ => quick 3741 (by decide)) (capEnd (by decide))))

private lemma row_1_6_3_1_2 : certified 3535460599234179 3402269063631360 [43] := branch (takeCase (fun _ => quick 41151 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3_1 : certified 4203877050219 3906164252160 [29, 43] := branch (takeCase row_1_6_3_1_1 (takeCase row_1_6_3_1_2 (capEnd (by decide))))

private lemma row_1_6_3_2_1 : certified 2803985992496073 2700136039305600 [43] := branch (takeCase (fun _ => quick 288057 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3_2 : certified 96689172155037 90004534643520 [29, 43] := branch (takeCase row_1_6_3_2_1 (capEnd (by decide)))

private lemma row_1_6_3 : certified 182777263053 162756843840 [23, 29, 43] := branch (takeCase row_1_6_3_1 (takeCase row_1_6_3_2 (capEnd (by decide))))

private lemma row_1_6_4_1_1 : certified 2072511385757967 1992166217821440 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_1_6_4_1 : certified 71465909853723 66405540594048 [29, 43] := branch (takeCase row_1_6_4_1_1 (capEnd (by decide)))

private lemma row_1_6_4 : certified 3107213471901 2766897524752 [23, 29, 43] := branch (takeCase row_1_6_4_1 (capEnd (by decide)))

private lemma row_1_6 : certified 37202781 31179472 [17, 23, 29, 43] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (capEnd (by decide))))))

private lemma row_1_7_1_1_1 : certified 4640265671349 4444945735680 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1975795874654863 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_1_7_1_1_2 : certified 134567704469121 129051591192576 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 49780097452092827 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_1_3 : certified 3902463429604509 3742644309442560 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_1 : certified 160009161081 148164857856 [29, 43] := branch (takeCase row_1_7_1_1_1 (takeCase row_1_7_1_1_2 (takeCase row_1_7_1_1_3 (capEnd (by decide)))))

private lemma row_1_7_1_2_1 : certified 106726110441027 102418957992960 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_2_2 : certified 3095057202789783 2973563747062272 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_2 : certified 3680210704863 3413965266432 [29, 43] := branch (takeCase row_1_7_1_2_1 (takeCase row_1_7_1_2_2 (capEnd (by decide))))

private lemma row_1_7_1_3_1 : certified 2454700540143621 2355821239910400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_3 : certified 84644846211849 78527374663680 [29, 43] := branch (takeCase row_1_7_1_3_1 (capEnd (by decide)))

private lemma row_1_7_1 : certified 6956920047 6173535744 [23, 29, 43] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase row_1_7_1_3 (capEnd (by decide)))))

private lemma row_1_7_2_1_1 : certified 78884516412933 75811018936320 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 41830165166428319 (by decide)) (capEnd (by decide))))

private lemma row_1_7_2_1_2 : certified 2287650975975057 2201046583117824 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2_1 : certified 2720155738377 2527033964544 [29, 43] := branch (takeCase row_1_7_2_1_1 (takeCase row_1_7_2_1_2 (capEnd (by decide))))

private lemma row_1_7_2_2_1 : certified 1814343877497459 1746812227991040 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2_2 : certified 62563581982671 58227074266368 [29, 43] := branch (takeCase row_1_7_2_2_1 (capEnd (by decide)))

private lemma row_1_7_2 : certified 118267640799 105293081856 [23, 29, 43] := branch (takeCase row_1_7_2_1 (takeCase row_1_7_2_2 (capEnd (by decide))))

private lemma row_1_7_3_1_1 : certified 1341036779019861 1289034263347200 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_1_7_3_1 : certified 46242647552409 42967808778240 [29, 43] := branch (takeCase row_1_7_3_1_1 (capEnd (by decide)))

private lemma row_1_7_3 : certified 2010549893583 1790325365760 [23, 29, 43] := branch (takeCase row_1_7_3_1 (capEnd (by decide)))

private lemma row_1_7 : certified 409230591 342974208 [17, 23, 29, 43] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (capEnd (by decide)))))

private lemma row_1_8_1_1_1 : certified 51042922384839 48894403299840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_8_1_1_2 : certified 1480244749160331 1419567509138688 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1_1 : certified 1760100771891 1629813443328 [29, 43] := branch (takeCase row_1_8_1_1_1 (takeCase row_1_8_1_1_2 (capEnd (by decide))))

private lemma row_1_8_1_2_1 : certified 1173987214851297 1126608542700480 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1_2 : certified 40482317753493 37553618090016 [29, 43] := branch (takeCase row_1_8_1_2_1 (capEnd (by decide)))

private lemma row_1_8_1 : certified 76526120517 67908893472 [23, 29, 43] := branch (takeCase row_1_8_1_1 (takeCase row_1_8_1_2 (capEnd (by decide))))

private lemma row_1_8_2_1_1 : certified 867729680542263 833921211836160 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_8_2_1 : certified 29921713122147 27797373727872 [29, 43] := branch (takeCase row_1_8_2_1_1 (capEnd (by decide)))

private lemma row_1_8_2 : certified 1300944048789 1158223905328 [23, 29, 43] := branch (takeCase row_1_8_2_1 (capEnd (by decide)))

private lemma row_1_8 : certified 4501536501 3772716304 [17, 23, 29, 43] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (capEnd (by decide))))

private lemma row_1_9_1_1_1 : certified 561472146233229 537838436505600 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_9_1_1 : certified 19361108490801 17927947883520 [29, 43] := branch (takeCase row_1_9_1_1_1 (capEnd (by decide)))

private lemma row_1_9_1 : certified 841787325687 746997828480 [23, 29, 43] := branch (takeCase row_1_9_1_1 (capEnd (by decide)))

private lemma row_1_9_2_1_1 : certified 9545026485964893 9173133333734400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_9_2_1 : certified 329138844343617 305771111124480 [29, 43] := branch (takeCase row_1_9_2_1_1 (capEnd (by decide)))

private lemma row_1_9_2 : certified 14310384536679 12740462963520 [23, 29, 43] := branch (takeCase row_1_9_2_1 (capEnd (by decide)))

private lemma row_1_9 : certified 49516901511 41499879360 [17, 23, 29, 43] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1_1_1 : certified 6176193608565519 5916222801768960 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_10_1_1 : certified 212972193398811 197207426725632 [29, 43] := branch (takeCase row_1_10_1_1_1 (capEnd (by decide)))

private lemma row_1_10_1 : certified 9259660582557 8216976113568 [23, 29, 43] := branch (takeCase row_1_10_1_1 (capEnd (by decide)))

private lemma row_1_10 : certified 544685916621 456498672976 [17, 23, 29, 43] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1 : certified 21 16 [11, 17, 23, 29, 43] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_21_45 : safe 33901716387 33561527040 1 45 48 :=
  scan_sound 33901716387 33561527040 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(51,0),(1117887426103,0),(3,0),(1144265826467,0),(33,0),(3,0),(32705847473,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(334413477727,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_21_141 : safe 33901716387 33561527040 1 141 29 :=
  scan_sound 33901716387 33561527040 1 141 [(3,0),(11,0),(5,0),(3,0),(1598816857181,0),(190578865159,0),(3,0),(5,0),(1226766938197,0),(3,0),(7,0),(984770487403,0),(3,0),(21,0),(13,0),(3,0),(87,0),(5,0),(3,0),(211516174811,0),(21,0),(3,0),(5,0),(11,0),(3,0),(645948514079,0),(581869752673,0),(3,0),(33,0)] (by decide)
private lemma b_2_1_1_1_1_21 : barrier 33901716387 33561527040 1 := block (n:=77) (join z_2_1_1_1_1_21_45 z_2_1_1_1_1_21_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_22_45 : safe 33901716387 33561527040 2 45 48 :=
  scan_sound 33901716387 33561527040 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(60769359402889,0),(54749160811441,0),(3,0),(21,0),(21,0),(3,0),(25976119348801,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(99575103328801,0),(3,0),(9263106859609,0),(7,0),(3,0),(21,0),(41874087466729,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_22_141 : safe 33901716387 33561527040 2 141 29 :=
  scan_sound 33901716387 33561527040 2 141 [(3,0),(11,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(237644231967001,0),(3,0),(7,0),(21,0),(3,0),(84533467322161,0),(13,0),(3,0),(131974780078201,0),(5,0),(3,0),(21,0),(261554325244009,0),(3,0),(5,0),(11,0),(3,0),(21,0),(21,0),(3,0),(142211710290121,0)] (by decide)
private lemma b_2_1_1_1_1_22 : barrier 33901716387 33561527040 2 := block (n:=77) (join z_2_1_1_1_1_22_45 z_2_1_1_1_1_22_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_23_45 : safe 33901716387 33561527040 3 45 48 :=
  scan_sound 33901716387 33561527040 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(51,0),(525219859844647,0),(3,0),(5164902774541883,0),(33,0),(3,0),(4119284601543377,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6229634962216543,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_23_141 : safe 33901716387 33561527040 3 141 29 :=
  scan_sound 33901716387 33561527040 3 141 [(3,0),(11,0),(5,0),(3,0),(51,0),(4540248058491799,0),(3,0),(5,0),(1479,0),(3,0),(7,0),(33626805610132627,0),(3,0),(21,0),(13,0),(3,0),(87,0),(5,0),(3,0),(41857930015715171,0),(21,0),(3,0),(5,0),(11,0),(3,0),(1479,0),(20445234952130017,0),(3,0),(33,0)] (by decide)
private lemma b_2_1_1_1_1_23 : barrier 33901716387 33561527040 3 := block (n:=77) (join z_2_1_1_1_1_23_45 z_2_1_1_1_1_23_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_24_45 : safe 33901716387 33561527040 4 45 40 :=
  scan_sound 33901716387 33561527040 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(134150787252280369,0),(33,0),(3,0),(488816974792027249,0),(934142918874659089,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_2_1_1_1_1_24 : barrier 33901716387 33561527040 4 := block (n:=40) z_2_1_1_1_1_24_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_25_45 : safe 33901716387 33561527040 5 45 6 :=
  scan_sound 33901716387 33561527040 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_1_1_1_1_25 : barrier 33901716387 33561527040 5 := block (n:=6) z_2_1_1_1_1_25_45 (by decide)
private lemma b_2_1_1_1_1_26 : barrier 33901716387 33561527040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1_2 : certified 33901716387 33561527040 [] := by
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

private lemma row_2_1_1_1_1 : certified 18335163 17729280 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase row_2_1_1_1_1_2 (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 11543369845801 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))))

private lemma row_2_1_1_1_2 : certified 531719727 514740096 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 17985728213 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 177911618656637 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_1_3 : certified 15419872083 14928053760 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 609459730969 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 7103967246367201 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_1_4 : certified 447176290407 432914150016 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 179281065666989 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_1_5 : certified 12968112421803 12554510941440 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 6338479048461649 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_1_6 : certified 376075260232287 364080817892736 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_1_7 : certified 10906182546736323 10558343719480320 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_1 : certified 632247 590976 [29, 43] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase row_2_1_1_1_3 (takeCase row_2_1_1_1_4 (takeCase row_2_1_1_1_5 (takeCase row_2_1_1_1_6 (takeCase row_2_1_1_1_7 (capEnd (by decide)))))))))

private lemma row_2_1_1_2_1 : certified 421708749 408512160 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2_2 : certified 12229553721 11860469712 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_2_3 : certified 354657057909 343967238720 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_2_4 : certified 10285054679361 9975063539952 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_2_5 : certified 298266585701469 289276856275680 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_2_6 : certified 8649730985342601 8389028845611792 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_2 : certified 14541681 13617072 [29, 43] := branch (takeCase row_2_1_1_2_1 (takeCase row_2_1_1_2_2 (takeCase row_2_1_1_2_3 (takeCase row_2_1_1_2_4 (takeCase row_2_1_1_2_5 (takeCase row_2_1_1_2_6 (capEnd (by decide))))))))

private lemma row_2_1_1_3_1 : certified 9699301227 9396518400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 3996388146961 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1465905224974489 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3_2 : certified 281279735583 272812250880 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 105132407773829 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3_3 : certified 8157112331907 7911868492800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 3746901558435721 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_3_4 : certified 236556257625303 229444499508480 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 37163176508973149 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_3_5 : certified 6860131471133787 6653890798963200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_3 : certified 334458663 313217280 [29, 43] := branch (takeCase row_2_1_1_3_1 (takeCase row_2_1_1_3_2 (takeCase row_2_1_1_3_3 (takeCase row_2_1_1_3_4 (takeCase row_2_1_1_3_5 (capEnd (by decide)))))))

private lemma row_2_1_1_4_1 : certified 223083928221 216120661920 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 111731785488407 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4_2 : certified 6469433918409 6274703217744 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1330424545607731 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4_3 : certified 187613583633861 181973597336640 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 42063072822565727 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4_4 : certified 5440793925381969 5277241526784624 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_4 : certified 7692549249 7204022064 [29, 43] := branch (takeCase row_2_1_1_4_1 (takeCase row_2_1_1_4_2 (takeCase row_2_1_1_4_3 (takeCase row_2_1_1_4_4 (capEnd (by decide))))))

private lemma row_2_1_1_5_1 : certified 5130930349083 4970775962880 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_5_2 : certified 148796980123407 144318195455616 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5_3 : certified 4315112423578803 4185393360744960 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_5 : certified 176928632727 165692532096 [29, 43] := branch (takeCase row_2_1_1_5_1 (takeCase row_2_1_1_5_2 (takeCase row_2_1_1_5_3 (capEnd (by decide)))))

private lemma row_2_1_1_6_1 : certified 118011398028909 114327847884960 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6_2 : certified 3422330542838361 3319318516926672 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 4069358552721 3810928262832 [29, 43] := branch (takeCase row_2_1_1_6_1 (takeCase row_2_1_1_6_2 (capEnd (by decide))))

private lemma row_2_1_1_7_1 : certified 2714262154664907 2629540502092800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_7 : certified 93595246712583 87651350069760 [29, 43] := branch (takeCase row_2_1_1_7_1 (capEnd (by decide)))

private lemma row_2_1_1 : certified 27489 24624 [23, 29, 43] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase row_2_1_1_7 (capEnd (by decide)))))))))

private lemma row_2_1_2_1_1 : certified 311697771 302382720 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 31091001617 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 54825961746713 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_2_1_2 : certified 9039235359 8779178304 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 5169215081413 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 2842539628558957 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_1_3 : certified 262137825411 254606250240 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 128585712103817 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_1_4 : certified 7601996936919 7383591336384 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 3748316813012509 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_1_5 : certified 220457911170651 214124158834560 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 71540476593470657 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_1_6 : certified 6393279423948879 6209600616281664 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_1 : certified 10748199 10079424 [29, 43] := branch (takeCase row_2_1_2_1_1 (takeCase row_2_1_2_1_2 (takeCase row_2_1_2_1_3 (takeCase row_2_1_2_1_4 (takeCase row_2_1_2_1_5 (takeCase row_2_1_2_1_6 (capEnd (by decide))))))))

private lemma row_2_1_2_2_1 : certified 7169048733 6967401840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2_2 : certified 207902413257 202286900088 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2_3 : certified 6029169984453 5866552349280 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2_4 : certified 174845929549137 170130250375848 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_2_5 : certified 5070531956924973 4933777493146320 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_2 : certified 247208577 232246728 [29, 43] := branch (takeCase row_2_1_2_2_1 (takeCase row_2_1_2_2_2 (takeCase row_2_1_2_2_3 (takeCase row_2_1_2_2_4 (takeCase row_2_1_2_2_5 (capEnd (by decide)))))))

private lemma row_2_1_2_3_1 : certified 164888120859 160262841600 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 87719892255233 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3_2 : certified 4781755504911 4652964501120 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 192955449023797 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3_3 : certified 138670909642419 134941312627200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 83785819552773113 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3_4 : certified 4021456379630151 3913303408283520 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_3 : certified 5685797271 5342094720 [29, 43] := branch (takeCase row_2_1_2_3_1 (takeCase row_2_1_2_3_2 (takeCase row_2_1_2_3_3 (takeCase row_2_1_2_3_4 (capEnd (by decide))))))

private lemma row_2_1_2_4_1 : certified 3792426779757 3686057956080 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 375133758147511 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4_2 : certified 109980376612953 107018549324856 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 64411028880235811 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4_3 : certified 3189430921775637 3103660799019360 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_4 : certified 130773337233 122868598536 [29, 43] := branch (takeCase row_2_1_2_4_1 (takeCase row_2_1_2_4_2 (takeCase row_2_1_2_4_3 (capEnd (by decide)))))

private lemma row_2_1_2_5_1 : certified 87225815934411 84779345589120 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5_2 : certified 2529548662097919 2461427000270784 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 3007786756359 2825978186304 [29, 43] := branch (takeCase row_2_1_2_5_1 (takeCase row_2_1_2_5_2 (capEnd (by decide))))

private lemma row_2_1_2_6_1 : certified 2006193766491453 1949924961149040 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_6 : certified 69179095396257 64997498704968 [29, 43] := branch (takeCase row_2_1_2_6_1 (capEnd (by decide)))

private lemma row_2_1_2 : certified 467313 419976 [23, 29, 43] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase row_2_1_2_6 (capEnd (by decide))))))))

private lemma row_2_1_3_1_1 : certified 5298862107 5141491200 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_1_2 : certified 153667001103 149274627840 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_1_3 : certified 4456343031987 4329135590400 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_1_4 : certified 129233947927623 125545103504640 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_1_5 : certified 3747784489901067 3640808173017600 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_1 : certified 182719383 171383040 [29, 43] := branch (takeCase row_2_1_3_1_1 (takeCase row_2_1_3_1_2 (takeCase row_2_1_3_1_3 (takeCase row_2_1_3_1_4 (takeCase row_2_1_3_1_5 (capEnd (by decide)))))))

private lemma row_2_1_3_2_1 : certified 121873828461 118468526400 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2_2 : certified 3534341025369 3439536216480 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2_3 : certified 102495889735701 99750499228800 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2_4 : certified 2972380802335329 2892768426586080 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_2 : certified 4202545809 3948950880 [29, 43] := branch (takeCase row_2_1_3_2_1 (takeCase row_2_1_3_2_2 (takeCase row_2_1_3_2_3 (takeCase row_2_1_3_2_4 (capEnd (by decide))))))

private lemma row_2_1_3_3_1 : certified 2803098054603 2724990336000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3_2 : certified 81289843583487 79115552755200 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3_3 : certified 2357405463921123 2294441862912000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_3 : certified 96658553607 90833011200 [29, 43] := branch (takeCase row_2_1_3_3_1 (takeCase row_2_1_3_3_2 (takeCase row_2_1_3_3_3 (capEnd (by decide)))))

private lemma row_2_1_3_4_1 : certified 64471255255869 62674991956800 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4_2 : certified 1869666402420201 1819663933145760 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 2223146732961 2089166398560 [29, 43] := branch (takeCase row_2_1_3_4_1 (takeCase row_2_1_3_4_2 (capEnd (by decide))))

private lemma row_2_1_3_5_1 : certified 1482838870884987 1441525029235200 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_5 : certified 51132374858103 48050834307840 [29, 43] := branch (takeCase row_2_1_3_5_1 (capEnd (by decide)))

private lemma row_2_1_3 : certified 7944321 7140960 [23, 29, 43] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase row_2_1_3_5 (capEnd (by decide)))))))

private lemma row_2_1_4_1_1 : certified 90080655819 87406335360 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 32837984355953 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 15869998927449977 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_4_1_2 : certified 2612339018751 2537697269952 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1017222754549861 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_1_3 : certified 75757831543779 73596134373120 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 24734796728150633 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_1_4 : certified 2196977114769591 2134290810364992 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_1 : certified 3106229511 2913544512 [29, 43] := branch (takeCase row_2_1_4_1_1 (takeCase row_2_1_4_1_2 (takeCase row_2_1_4_1_3 (takeCase row_2_1_4_1_4 (capEnd (by decide))))))

private lemma row_2_1_4_2_1 : certified 2071855083837 2013987643920 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2_2 : certified 60083797431273 58472774595144 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2_3 : certified 1742430125506917 1695777596180640 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_2 : certified 71443278753 67132921464 [29, 43] := branch (takeCase row_2_1_4_2_1 (takeCase row_2_1_4_2_2 (takeCase row_2_1_4_2_3 (capEnd (by decide)))))

private lemma row_2_1_4_3_1 : certified 47652666928251 46325357740800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 24276002063132897 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3_2 : certified 1381927340919279 1344979553074560 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_3 : certified 1643195411319 1544178591360 [29, 43] := branch (takeCase row_2_1_4_3_1 (takeCase row_2_1_4_3_2 (capEnd (by decide))))

private lemma row_2_1_4_4_1 : certified 1096011339349773 1065486869969040 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_4 : certified 37793494460337 35516228998968 [29, 43] := branch (takeCase row_2_1_4_4_1 (capEnd (by decide)))

private lemma row_2_1_4 : certified 135053457 121397688 [23, 29, 43] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase row_2_1_4_4 (capEnd (by decide))))))

private lemma row_2_1_5_1_1 : certified 1531371148923 1485908686080 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_5_1_2 : certified 44409763318767 43140882185856 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_1_3 : certified 1287883136244243 1251135113679360 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_1 : certified 52805901687 49530289536 [29, 43] := branch (takeCase row_2_1_5_1_1 (takeCase row_2_1_5_1_2 (takeCase row_2_1_5_1_3 (capEnd (by decide)))))

private lemma row_2_1_5_2_1 : certified 35221536425229 34237812641760 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2_2 : certified 1021424556331641 994037827032432 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_2 : certified 1214535738801 1141260421392 [29, 43] := branch (takeCase row_2_1_5_2_1 (takeCase row_2_1_5_2_2 (capEnd (by decide))))

private lemma row_2_1_5_3_1 : certified 810095337780267 787531603622400 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_3 : certified 27934321992423 26251053454080 [29, 43] := branch (takeCase row_2_1_5_3_1 (capEnd (by decide)))

private lemma row_2_1_5 : certified 2295908769 2063762064 [23, 29, 43] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase row_2_1_5_3 (capEnd (by decide)))))

private lemma row_2_1_6_1_1 : certified 26033309531691 25260448648320 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 9005290662325457 (by decide)) (capEnd (by decide))))

private lemma row_2_1_6_1_2 : certified 754965976419039 733395025756224 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_1 : certified 897700328679 842014954944 [29, 43] := branch (takeCase row_2_1_6_1_1 (takeCase row_2_1_6_1_2 (capEnd (by decide))))

private lemma row_2_1_6_2_1 : certified 598766119228893 582042837605040 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_2 : certified 20647107559617 19401427920168 [29, 43] := branch (takeCase row_2_1_6_2_1 (capEnd (by decide)))

private lemma row_2_1_6 : certified 39030449073 35083956456 [23, 29, 43] := branch (takeCase row_2_1_6_1 (takeCase row_2_1_6_2 (capEnd (by decide))))

private lemma row_2_1_7_1_1 : certified 442566262038747 429427628006400 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7_1 : certified 15260905587543 14314254266880 [29, 43] := branch (takeCase row_2_1_7_1_1 (capEnd (by decide)))

private lemma row_2_1_7_2_1 : certified 10179024026891181 9894728261980800 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7_2 : certified 351000828513489 329824275399360 [29, 43] := branch (takeCase row_2_1_7_2_1 (capEnd (by decide)))

private lemma row_2_1_7 : certified 663517634241 596427261120 [23, 29, 43] := branch (takeCase row_2_1_7_1 (takeCase row_2_1_7_2 (capEnd (by decide))))

private lemma row_2_1_8_1_1 : certified 7523626454658699 7300269677093760 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_8_1 : certified 259435394988231 243342322569792 [29, 43] := branch (takeCase row_2_1_8_1_1 (capEnd (by decide)))

private lemma row_2_1_8 : certified 11279799782097 10139263440408 [23, 29, 43] := branch (takeCase row_2_1_8_1 (capEnd (by decide)))

private lemma row_2_1 : certified 1617 1368 [17, 23, 29, 43] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (capEnd (by decide))))))))))

private lemma row_2_2_1_1_1 : certified 201686793 196499520 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_1_2 : certified 5848916997 5705036064 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_1_3 : certified 169618592913 165452595840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_1_4 : certified 4918939194477 4798131829344 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_1_5 : certified 142649236639833 139145829600960 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_1_6 : certified 4136827862555157 4035229064977824 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_1 : certified 6954717 6549984 [29, 43] := branch (takeCase row_2_2_1_1_1 (takeCase row_2_2_1_1_2 (takeCase row_2_2_1_1_3 (takeCase row_2_2_1_1_4 (takeCase row_2_2_1_1_5 (takeCase row_2_2_1_1_6 (capEnd (by decide))))))))

private lemma row_2_2_1_2_1 : certified 4638796239 4527676440 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2_2 : certified 134525090931 131453539308 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2_3 : certified 3901227636999 3812303562480 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2_4 : certified 113135601472971 110556954234468 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_2_5 : certified 3280932442716159 3206151823722120 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_2 : certified 159958491 150922548 [29, 43] := branch (takeCase row_2_2_1_2_1 (takeCase row_2_2_1_2_2 (takeCase row_2_2_1_2_3 (takeCase row_2_2_1_2_4 (takeCase row_2_2_1_2_5 (capEnd (by decide)))))))

private lemma row_2_2_1_3_1 : certified 106692313497 104144745600 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3_2 : certified 3094077091413 3023669113920 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3_3 : certified 89728235650977 87689875795200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3_4 : certified 2602118833878333 2543009869552320 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_3 : certified 3679045293 3471491520 [29, 43] := branch (takeCase row_2_2_1_3_1 (takeCase row_2_2_1_3_2 (takeCase row_2_2_1_3_3 (takeCase row_2_2_1_3_4 (capEnd (by decide))))))

private lemma row_2_2_1_4_1 : certified 2453923210431 2395337336280 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4_2 : certified 71163773102499 69544627329996 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4_3 : certified 2063749419972471 2016874037147760 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_4 : certified 84618041739 79844577876 [29, 43] := branch (takeCase row_2_2_1_4_1 (takeCase row_2_2_1_4_2 (takeCase row_2_2_1_4_3 (capEnd (by decide)))))

private lemma row_2_2_1_5_1 : certified 56440233839913 55092766921920 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5_2 : certified 1636766781357477 1599526666299744 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 1946214959997 1836425564064 [29, 43] := branch (takeCase row_2_2_1_5_1 (takeCase row_2_2_1_5_2 (capEnd (by decide))))

private lemma row_2_2_1_6_1 : certified 1298125378317999 1267133647391640 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_6 : certified 44762944079931 42237788246388 [29, 43] := branch (takeCase row_2_2_1_6_1 (capEnd (by decide)))

private lemma row_2_2_1 : certified 302379 272916 [23, 29, 43] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase row_2_2_1_6 (capEnd (by decide))))))))

private lemma row_2_2_2_1_1 : certified 3428675481 3351408480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_1_2 : certified 99431588949 97302559536 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_1_3 : certified 2883516079521 2821885940160 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_1_4 : certified 83621966306109 81834803978256 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_1_5 : certified 2425037022877161 2373209427083040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_1 : certified 118230189 111713616 [29, 43] := branch (takeCase row_2_2_2_1_1 (takeCase row_2_2_2_1_2 (takeCase row_2_2_2_1_3 (takeCase row_2_2_2_1_4 (takeCase row_2_2_2_1_5 (capEnd (by decide)))))))

private lemma row_2_2_2_2_1 : certified 78859536063 77222037060 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2_2 : certified 2286926545827 2242013142642 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2_3 : certified 66320869828983 65020955204520 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2_4 : certified 1923305225040507 1885610274998982 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_2 : certified 2719294347 2574067902 [29, 43] := branch (takeCase row_2_2_2_2_1 (takeCase row_2_2_2_2_2 (takeCase row_2_2_2_2_3 (takeCase row_2_2_2_2_4 (capEnd (by decide))))))

private lemma row_2_2_2_3_1 : certified 1813769329449 1776246494400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3_2 : certified 52599310554021 51570356554080 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3_3 : certified 1525380006066609 1495599548284800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 62543769981 59208216480 [29, 43] := branch (takeCase row_2_2_2_3_1 (takeCase row_2_2_2_3_2 (takeCase row_2_2_2_3_3 (capEnd (by decide)))))

private lemma row_2_2_2_4_1 : certified 41716694577327 40853809013220 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4_2 : certified 1209784142742483 1186122255017154 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 1438506709563 1361793633774 [29, 43] := branch (takeCase row_2_2_2_4_1 (takeCase row_2_2_2_4_2 (capEnd (by decide))))

private lemma row_2_2_2_5_1 : certified 959483975278521 939637746946080 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_5 : certified 33085654319949 31321258231536 [29, 43] := branch (takeCase row_2_2_2_5_1 (capEnd (by decide)))

private lemma row_2_2_2 : certified 5140443 4654734 [23, 29, 43] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase row_2_2_2_5 (capEnd (by decide)))))))

private lemma row_2_2_3_1_1 : certified 58287483177 56984860800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_3_1_2 : certified 1690337012133 1654460458560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_1_3 : certified 49019773351857 47981252793600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_1_4 : certified 1421573427203853 1391458230509760 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_1 : certified 2009913213 1899495360 [29, 43] := branch (takeCase row_2_2_3_1_1 (takeCase row_2_2_3_1_2 (takeCase row_2_2_3_1_3 (takeCase row_2_2_3_1_4 (capEnd (by decide))))))

private lemma row_2_2_3_2_1 : certified 1340612113071 1313026167600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2_2 : certified 38877751279059 38121526399320 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2_3 : certified 1127454787092711 1105568033119200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_2 : certified 46228003899 43767538920 [29, 43] := branch (takeCase row_2_2_3_2_1 (takeCase row_2_2_3_2_2 (takeCase row_2_2_3_2_3 (capEnd (by decide)))))

private lemma row_2_2_3_3_1 : certified 30834078600633 30201976224000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3_2 : certified 894188279418357 876864043036800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_3 : certified 1063244089677 1006732540800 [29, 43] := branch (takeCase row_2_2_3_3_1 (takeCase row_2_2_3_3_2 (capEnd (by decide))))

private lemma row_2_2_3_4_1 : certified 709183807814559 694647827521200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_4 : certified 24454614062571 23154927584040 [29, 43] := branch (takeCase row_2_2_3_4_1 (capEnd (by decide)))

private lemma row_2_2_3 : certified 87387531 79145640 [23, 29, 43] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase row_2_2_3_4 (capEnd (by decide))))))

private lemma row_2_2_4_1_1 : certified 990887214009 968753550240 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_4_1_2 : certified 28735729206261 28126144741968 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_1_3 : certified 833336146981569 815690489302080 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_1 : certified 34168524621 32291785008 [29, 43] := branch (takeCase row_2_2_4_1_1 (takeCase row_2_2_4_1_2 (takeCase row_2_2_4_1_3 (capEnd (by decide)))))

private lemma row_2_2_4_2_1 : certified 22790405922207 22321696386780 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2_2 : certified 660921771744003 648073251762846 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_2 : certified 785876066283 744056546226 [29, 43] := branch (takeCase row_2_2_4_2_1 (takeCase row_2_2_4_2_2 (capEnd (by decide))))

private lemma row_2_2_4_3_1 : certified 524179336210761 513439381627200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_3 : certified 18075149524509 17114646054240 [29, 43] := branch (takeCase row_2_2_4_3_1 (capEnd (by decide)))

private lemma row_2_2_4 : certified 1485588027 1345491042 [23, 29, 43] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase row_2_2_4_3 (capEnd (by decide)))))

private lemma row_2_2_5_1_1 : certified 16845082638153 16468821270720 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_5_1_2 : certified 488507396506437 478144777559904 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_1 : certified 580864918557 548960709024 [29, 43] := branch (takeCase row_2_2_5_1_1 (takeCase row_2_2_5_1_2 (capEnd (by decide))))

private lemma row_2_2_5_2_1 : certified 387436900677519 379469090112840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_2_2 : certified 11235670119648051 11017252582942788 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_2 : certified 13359893126811 12648969670428 [29, 43] := branch (takeCase row_2_2_5_2_1 (takeCase row_2_2_5_2_2 (capEnd (by decide))))

private lemma row_2_2_5_3_1 : certified 8911048715582937 8728475273481600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_3 : certified 307277541916653 290949175782720 [29, 43] := branch (takeCase row_2_2_5_3_1 (capEnd (by decide)))

private lemma row_2_2_5 : certified 25254996459 22873362876 [23, 29, 43] := branch (takeCase row_2_2_5_1 (takeCase row_2_2_5_2 (takeCase row_2_2_5_3 (capEnd (by decide)))))

private lemma row_2_2_6_1_1 : certified 286366404848601 279969972518880 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6_1_2 : certified 8304625740609429 8128461535464816 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6_1 : certified 9874703615469 9332332417296 [29, 43] := branch (takeCase row_2_2_6_1_1 (takeCase row_2_2_6_1_2 (capEnd (by decide))))

private lemma row_2_2_6_2_1 : certified 6586427311517823 6450974783455860 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6_2 : certified 227118183155787 215032492781862 [29, 43] := branch (takeCase row_2_2_6_2_1 (capEnd (by decide)))

private lemma row_2_2_6 : certified 429334939803 388847184054 [23, 29, 43] := branch (takeCase row_2_2_6_1 (takeCase row_2_2_6_2 (capEnd (by decide))))

private lemma row_2_2_7_1_1 : certified 4868228882426217 4759489543737600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_7_1 : certified 167869961462973 158649651457920 [29, 43] := branch (takeCase row_2_2_7_1_1 (capEnd (by decide)))

private lemma row_2_2_7 : certified 7298693976651 6610402144080 [23, 29, 43] := branch (takeCase row_2_2_7_1 (capEnd (by decide)))

private lemma row_2_2 : certified 17787 15162 [17, 23, 29, 43] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (capEnd (by decide)))))))))

private lemma row_2_3_1_1_1 : certified 2218554723 2162972160 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 112459491049 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1989991673394481 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))))

private lemma row_2_3_1_1_2 : certified 64338086967 62798291712 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 29253713140541 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 12608363591472677 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_1_3 : certified 1865804522043 1821222558720 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 625279769435809 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_1_4 : certified 54108331139247 52815526301952 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 18204459062413397 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_1_5 : certified 1569141603038163 1531650334855680 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_1 : certified 76501887 72099072 [29, 43] := branch (takeCase row_2_3_1_1_1 (takeCase row_2_3_1_1_2 (takeCase row_2_3_1_1_3 (takeCase row_2_3_1_1_4 (takeCase row_2_3_1_1_5 (capEnd (by decide)))))))

private lemma row_2_3_1_2_1 : certified 51026758629 49838483520 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2_2 : certified 1479776000241 1446977304864 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2_3 : certified 42913504006989 41964003123840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2_4 : certified 1244491616202681 1216957751874144 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_2 : certified 1759543401 1661282784 [29, 43] := branch (takeCase row_2_3_1_2_1 (takeCase row_2_3_1_2_2 (takeCase row_2_3_1_2_3 (takeCase row_2_3_1_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_3_1 : certified 1173615448467 1146375244800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3_2 : certified 34034848005543 33283094607360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3_3 : certified 987010592160747 965247956121600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 40469498223 38212508160 [29, 43] := branch (takeCase row_2_3_1_3_1 (takeCase row_2_3_1_3_2 (takeCase row_2_3_1_3_3 (capEnd (by decide)))))

private lemma row_2_3_1_4_1 : certified 26993155314741 26366720754240 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4_2 : certified 782801504127489 765513792564768 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_4 : certified 930798459129 878890691808 [29, 43] := branch (takeCase row_2_3_1_4_1 (takeCase row_2_3_1_4_2 (capEnd (by decide))))

private lemma row_2_3_1_5_1 : certified 620842572239043 606434667471360 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_5 : certified 21408364559967 20214488915712 [29, 43] := branch (takeCase row_2_3_1_5_1 (capEnd (by decide)))

private lemma row_2_3_1 : certified 3326169 3004128 [23, 29, 43] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase row_2_3_1_5 (capEnd (by decide)))))))

private lemma row_2_3_2_1_1 : certified 37715430291 36890691840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_2_1_2 : certified 1093747478439 1071059753088 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_1_3 : certified 31718676874731 31061962529280 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_1_4 : certified 919841629367199 900798143038848 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_1 : certified 1300532079 1229689728 [29, 43] := branch (takeCase row_2_3_2_1_1 (takeCase row_2_3_2_1_2 (takeCase row_2_3_2_1_3 (takeCase row_2_3_2_1_4 (capEnd (by decide))))))

private lemma row_2_3_2_2_1 : certified 867454896693 850023024480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2_2 : certified 25156192004097 24679001810736 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2_3 : certified 729529568118813 715719386612160 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_2 : certified 29912237817 28334100816 [29, 43] := branch (takeCase row_2_3_2_2_1 (takeCase row_2_3_2_2_2 (takeCase row_2_3_2_2_3 (capEnd (by decide)))))

private lemma row_2_3_2_3_1 : certified 19951462623939 19552066675200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3_2 : certified 578592416094231 567661669136640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_3 : certified 687981469791 651735555840 [29, 43] := branch (takeCase row_2_3_2_3_1 (takeCase row_2_3_2_3_2 (capEnd (by decide))))

private lemma row_2_3_2_4_1 : certified 458883640350597 449699070641760 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_4 : certified 15823573805193 14989969021392 [29, 43] := branch (takeCase row_2_3_2_4_1 (capEnd (by decide)))

private lemma row_2_3_2_5_1 : certified 10554323728063731 10343080161872640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_5 : certified 363942197519439 344769338729088 [29, 43] := branch (takeCase row_2_3_2_5_1 (capEnd (by decide)))

private lemma row_2_3_2 : certified 56544873 51237072 [23, 29, 43] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase row_2_3_2_4 (takeCase row_2_3_2_5 (capEnd (by decide)))))))

private lemma row_2_3_3_1_1 : certified 641162314947 627261926400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_3_1_2 : certified 18593707133463 18211504596480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_1_3 : certified 539217506870427 528154542028800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_1 : certified 22109045343 20908730880 [29, 43] := branch (takeCase row_2_3_3_1_1 (takeCase row_2_3_3_1_2 (takeCase row_2_3_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_3_2_1 : certified 14746733243781 14453160220800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2_2 : certified 427655264069649 419623418410560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_2 : certified 508508042889 481772007360 [29, 43] := branch (takeCase row_2_3_3_2_1 (takeCase row_2_3_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_3_1 : certified 339174864606963 332448820992000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_3_2 : certified 9836071073601927 9652097436134400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_3 : certified 11695684986447 11081627366400 [29, 43] := branch (takeCase row_2_3_3_3_1 (takeCase row_2_3_3_3_2 (capEnd (by decide))))

private lemma row_2_3_3_4_1 : certified 7801021885960149 7646349018729600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_4 : certified 269000754688281 254878300624320 [29, 43] := branch (takeCase row_2_3_3_4_1 (capEnd (by decide)))

private lemma row_2_3_3 : certified 961262841 871197120 [23, 29, 43] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase row_2_3_3_3 (takeCase row_2_3_3_4 (capEnd (by decide))))))

private lemma row_2_3_4_1_1 : certified 10899759354099 10663572913920 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_4_1_2 : certified 316093021268871 309599066934144 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_1_3 : certified 9166697616797259 8978728393520640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_1 : certified 375853770831 355452430464 [29, 43] := branch (takeCase row_2_3_4_1_1 (takeCase row_2_3_4_1_2 (takeCase row_2_3_4_1_3 (capEnd (by decide)))))

private lemma row_2_3_4_2_1 : certified 250694465144277 245706492558240 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_4_2_2 : certified 7270139489184033 7133678500607568 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_2 : certified 8644636729113 8190216418608 [29, 43] := branch (takeCase row_2_3_4_2_1 (takeCase row_2_3_4_2_2 (capEnd (by decide))))

private lemma row_2_3_4_3_1 : certified 5765972698318371 5651693644377600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_3 : certified 198826644769599 188389788145920 [29, 43] := branch (takeCase row_2_3_4_3_1 (capEnd (by decide)))

private lemma row_2_3_4 : certified 16341468297 14810517936 [23, 29, 43] := branch (takeCase row_2_3_4_1 (takeCase row_2_3_4_2 (takeCase row_2_3_4_3 (capEnd (by decide)))))

private lemma row_2_3_5_1_1 : certified 185295909019683 181280859701760 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_5_1_2 : certified 5373581361570807 5263187626674432 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5_1 : certified 6389514104127 6042695323392 [29, 43] := branch (takeCase row_2_3_5_1_1 (takeCase row_2_3_5_1_2 (capEnd (by decide))))

private lemma row_2_3_5_2_1 : certified 4261805907452709 4177013142294720 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5_2 : certified 146958824394921 139233771409824 [29, 43] := branch (takeCase row_2_3_5_2_1 (capEnd (by decide)))

private lemma row_2_3_5 : certified 277804961049 251778971808 [23, 29, 43] := branch (takeCase row_2_3_5_1 (takeCase row_2_3_5_2 (capEnd (by decide))))

private lemma row_2_3_6_1_1 : certified 3150030453334611 3081774735095040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_6_1 : certified 108621739770159 102725824503168 [29, 43] := branch (takeCase row_2_3_6_1_1 (capEnd (by decide)))

private lemma row_2_3_6 : certified 4722684337833 4280242687632 [23, 29, 43] := branch (takeCase row_2_3_6_1 (capEnd (by decide)))

private lemma row_2_3 : certified 195657 166896 [17, 23, 29, 43] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (capEnd (by decide))))))))

private lemma row_2_4_1_1_1 : certified 24404101953 23794171200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 9446945281499 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 8571951035504051 (by decide)) (capEnd (by decide))))))

private lemma row_2_4_1_1_2 : certified 707718956637 690824103840 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 92619463172311 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_1_3 : certified 20523849742473 20034692150400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 12531322346318339 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_1_4 : certified 595191642531717 581006865500640 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_1 : certified 841520757 793139040 [29, 43] := branch (takeCase row_2_4_1_1_1 (takeCase row_2_4_1_1_2 (takeCase row_2_4_1_1_3 (takeCase row_2_4_1_1_4 (capEnd (by decide))))))

private lemma row_2_4_1_2_1 : certified 561294344919 548257361400 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2_2 : certified 16277536002651 15917738725980 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2_3 : certified 472048544076879 461632698298800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_2 : certified 19354977411 18275245380 [29, 43] := branch (takeCase row_2_4_1_2_1 (takeCase row_2_4_1_2_2 (takeCase row_2_4_1_2_3 (capEnd (by decide)))))

private lemma row_2_4_1_3_1 : certified 12909769933137 12610910736000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3_2 : certified 374383328060973 366136775035200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_3_3 : certified 10857116513768217 10618386839712000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_3 : certified 445164480453 420363691200 [29, 43] := branch (takeCase row_2_4_1_3_1 (takeCase row_2_4_1_3_2 (takeCase row_2_4_1_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_4_1 : certified 296924708462151 290051938351800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_4_2 : certified 8610816545402379 8421174610147260 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_4 : certified 10238783050419 9668397945060 [29, 43] := branch (takeCase row_2_4_1_4_1 (takeCase row_2_4_1_4_2 (capEnd (by decide))))

private lemma row_2_4_1_5_1 : certified 6829268294629473 6671195573515200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_5 : certified 235492010159637 222373185783840 [29, 43] := branch (takeCase row_2_4_1_5_1 (capEnd (by decide)))

private lemma row_2_4_1 : certified 36587859 33047460 [23, 29, 43] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase row_2_4_1_4 (takeCase row_2_4_1_5 (capEnd (by decide)))))))

private lemma row_2_4_2_1_1 : certified 414869733201 405822808800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_2_1_2 : certified 12031222262829 11782388882160 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_1_3 : certified 348905445622041 341702805009600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_1_4 : certified 10118257923039189 9909394872705360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_1 : certified 14305852869 13527426960 [29, 43] := branch (takeCase row_2_4_2_1_1 (takeCase row_2_4_2_1_2 (takeCase row_2_4_2_1_3 (takeCase row_2_4_2_1_4 (capEnd (by decide))))))

private lemma row_2_4_2_2_1 : certified 9542003863623 9350833886100 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2_2 : certified 276718112045067 271485877159770 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_2_3 : certified 8024825249306943 7873402132096200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_2 : certified 329034615987 311694462870 [29, 43] := branch (takeCase row_2_4_2_2_1 (takeCase row_2_4_2_2_2 (takeCase row_2_4_2_2_3 (capEnd (by decide)))))

private lemma row_2_4_2_3_1 : certified 219466088863329 215086088664000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_3_2 : certified 6364516577036541 6244666107544800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_3 : certified 7567796167701 7169536288800 [29, 43] := branch (takeCase row_2_4_2_3_1 (takeCase row_2_4_2_3_2 (capEnd (by decide))))

private lemma row_2_4_2_4_1 : certified 5047720043856567 4946996948555700 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_4 : certified 174059311857123 164899898285190 [29, 43] := branch (takeCase row_2_4_2_4_1 (capEnd (by decide)))

private lemma row_2_4_2 : certified 621993603 563642790 [23, 29, 43] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase row_2_4_2_3 (takeCase row_2_4_2_4 (capEnd (by decide))))))

private lemma row_2_4_3_1_1 : certified 7052785464417 6900309648000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_1_2 : certified 204530778468093 200338990113600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_1_3 : certified 5931392575574697 5810060723616000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_1 : certified 243199498773 230010321600 [29, 43] := branch (takeCase row_2_4_3_1_1 (takeCase row_2_4_3_1_2 (takeCase row_2_4_3_1_3 (capEnd (by decide)))))

private lemma row_2_4_3_2_1 : certified 162214065681591 158994634806000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_2_2 : certified 4704207904766139 4616144230534200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_2 : certified 5593588471779 5299821160200 [29, 43] := branch (takeCase row_2_4_3_2_1 (takeCase row_2_4_3_2_2 (capEnd (by decide))))

private lemma row_2_4_3_3_1 : certified 3730923510676593 3657164113440000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_3 : certified 128652534850917 121905470448000 [29, 43] := branch (takeCase row_2_4_3_3_1 (capEnd (by decide)))

private lemma row_2_4_3 : certified 10573891251 9583763400 [23, 29, 43] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (takeCase row_2_4_3_3 (capEnd (by decide)))))

private lemma row_2_4_4_1_1 : certified 119897352895089 117306585914400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_4_1_2 : certified 3477023233957581 3405801211048080 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4_1 : certified 4134391479141 3910219530480 [29, 43] := branch (takeCase row_2_4_4_1_1 (takeCase row_2_4_4_1_2 (capEnd (by decide))))

private lemma row_2_4_4_2_1 : certified 2757639116587047 2702939250444300 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4_2 : certified 95091004020243 90097975014810 [29, 43] := branch (takeCase row_2_4_4_2_1 (capEnd (by decide)))

private lemma row_2_4_4 : certified 179756151267 162925813770 [23, 29, 43] := branch (takeCase row_2_4_4_1 (takeCase row_2_4_4_2 (capEnd (by decide))))

private lemma row_2_4_5_1_1 : certified 2038254999216513 1994213282443200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_5_1 : certified 70284655145397 66473776081440 [29, 43] := branch (takeCase row_2_4_5_1_1 (capEnd (by decide)))

private lemma row_2_4_5 : certified 3055854571539 2769740670060 [23, 29, 43] := branch (takeCase row_2_4_5_1 (capEnd (by decide)))

private lemma row_2_4 : certified 2152227 1835970 [17, 23, 29, 43] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (capEnd (by decide)))))))

private lemma row_2_5_1_1_1 : certified 268445121483 261737360640 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_1_1_2 : certified 7784908523007 7599108037248 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_1_3 : certified 225762347167203 220382857658880 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_1_4 : certified 6547108067848887 6391111596686208 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_1 : certified 9256728327 8724578688 [29, 43] := branch (takeCase row_2_5_1_1_1 (takeCase row_2_5_1_1_2 (takeCase row_2_5_1_1_3 (takeCase row_2_5_1_1_4 (capEnd (by decide))))))

private lemma row_2_5_1_2_1 : certified 6174237794109 6030865018080 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_1_2_2 : certified 179052896029161 175096114358256 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2_3 : certified 5192533984845669 5077988345223360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_2 : certified 212904751521 201028833936 [29, 43] := branch (takeCase row_2_5_1_2_1 (takeCase row_2_5_1_2_2 (takeCase row_2_5_1_2_3 (capEnd (by decide)))))

private lemma row_2_5_1_3_1 : certified 142007469264507 138720801139200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_3_2 : certified 4118216608670703 4027527259741440 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_3 : certified 4896809284983 4624026704640 [29, 43] := branch (takeCase row_2_5_1_3_1 (takeCase row_2_5_1_3_2 (capEnd (by decide))))

private lemma row_2_5_1_4_1 : certified 3266171793083661 3190589331924960 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_4 : certified 112626613554609 106352977730832 [29, 43] := branch (takeCase row_2_5_1_4_1 (capEnd (by decide)))

private lemma row_2_5_1 : certified 402466449 363524112 [23, 29, 43] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase row_2_5_1_3 (takeCase row_2_5_1_4 (capEnd (by decide))))))

private lemma row_2_5_2_1_1 : certified 4563567065211 4464076095360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_2_1_2 : certified 132343444891119 129607009301952 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_1_3 : certified 3837959901842451 3758752072293120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_1 : certified 157364381559 148802536512 [29, 43] := branch (takeCase row_2_5_2_1_1 (takeCase row_2_5_2_1_2 (takeCase row_2_5_2_1_3 (capEnd (by decide)))))

private lemma row_2_5_2_2_1 : certified 104962042499853 102859753363920 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_2_2 : certified 3043899232495737 2986361505999144 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_2 : certified 3619380775857 3428658445464 [29, 43] := branch (takeCase row_2_5_2_2_1 (takeCase row_2_5_2_2_2 (capEnd (by decide))))

private lemma row_2_5_2_3_1 : certified 2414126977496619 2365960330540800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_3 : certified 83245757844711 78865344351360 [29, 43] := branch (takeCase row_2_5_2_3_1 (capEnd (by decide)))

private lemma row_2_5_2 : certified 6841929633 6200105688 [23, 29, 43] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase row_2_5_2_3 (capEnd (by decide)))))

private lemma row_2_5_3_1_1 : certified 77580640108587 75903834585600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_3_1_2 : certified 2249838563149023 2203741330801920 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3_1 : certified 2675194486503 2530127819520 [29, 43] := branch (takeCase row_2_5_3_1_1 (takeCase row_2_5_3_1_2 (capEnd (by decide))))

private lemma row_2_5_3_2_1 : certified 1784354722497501 1748950855243200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3_2 : certified 61529473189569 58298361841440 [29, 43] := branch (takeCase row_2_5_3_2_1 (capEnd (by decide)))

private lemma row_2_5_3 : certified 116312803761 105421992480 [23, 29, 43] := branch (takeCase row_2_5_3_1 (takeCase row_2_5_3_2 (capEnd (by decide))))

private lemma row_2_5_4_1_1 : certified 1318870881845979 1290379728919680 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_4_1 : certified 45478306270551 43012657630656 [29, 43] := branch (takeCase row_2_5_4_1_1 (capEnd (by decide)))

private lemma row_2_5_4 : certified 1977317663937 1792194067944 [23, 29, 43] := branch (takeCase row_2_5_4_1 (capEnd (by decide)))

private lemma row_2_5 : certified 23674497 20195784 [17, 23, 29, 43] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (capEnd (by decide))))))

private lemma row_2_6_1_1_1 : certified 2952896336313 2879112444480 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))))

private lemma row_2_6_1_1_2 : certified 85633993753077 83590231304736 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_1_3 : certified 2483385818839233 2424212678252160 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_1 : certified 101824011597 95970414816 [29, 43] := branch (takeCase row_2_6_1_1_1 (takeCase row_2_6_1_1_2 (takeCase row_2_6_1_1_3 (capEnd (by decide)))))

private lemma row_2_6_1_2_1 : certified 67916615735199 66339549241560 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2_2 : certified 1969581856320771 1926058246313292 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_2 : certified 2341952266731 2211318308052 [29, 43] := branch (takeCase row_2_6_1_2_1 (takeCase row_2_6_1_2_2 (capEnd (by decide))))

private lemma row_2_6_1_3_1 : certified 1562082161909577 1525929595574400 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_3 : certified 53864902134813 50864319852480 [29, 43] := branch (takeCase row_2_6_1_3_1 (capEnd (by decide)))

private lemma row_2_6_1 : certified 4427130939 3998767284 [23, 29, 43] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase row_2_6_1_3 (capEnd (by decide)))))

private lemma row_2_6_2_1_1 : certified 50199237717321 49104862247520 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_6_2_1_2 : certified 1455777893802309 1425677833919664 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2_1 : certified 1731008197149 1636828741584 [29, 43] := branch (takeCase row_2_6_2_1_1 (takeCase row_2_6_2_1_2 (capEnd (by decide))))

private lemma row_2_6_2_2_1 : certified 1154582467498383 1131457867619940 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2_2 : certified 39813188534427 37715262253998 [29, 43] := branch (takeCase row_2_6_2_2_1 (capEnd (by decide)))

private lemma row_2_6_2 : certified 75261225963 68201197566 [23, 29, 43] := branch (takeCase row_2_6_2_1 (takeCase row_2_6_2_2 (capEnd (by decide))))

private lemma row_2_6_3_1_1 : certified 853387041194457 834942608899200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_3_1 : certified 29427139351533 27831420296640 [29, 43] := branch (takeCase row_2_6_3_1_1 (capEnd (by decide)))

private lemma row_2_6_3 : certified 1279440841371 1159642512360 [23, 29, 43] := branch (takeCase row_2_6_3_1 (capEnd (by decide)))

private lemma row_2_6 : certified 260419467 222153738 [17, 23, 29, 43] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (capEnd (by decide)))))

private lemma row_2_7_1_1_1 : certified 32481859699443 31670238366720 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 16710141000347449 (by decide)) (capEnd (by decide))))

private lemma row_2_7_1_1_2 : certified 941973931283847 919492587247104 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1_1 : certified 1120064127567 1055674612224 [29, 43] := branch (takeCase row_2_7_1_1_1 (takeCase row_2_7_1_1_2 (capEnd (by decide))))

private lemma row_2_7_1_2_1 : certified 747082773087189 729735075699840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1_2 : certified 25761474934041 24324502523328 [29, 43] := branch (takeCase row_2_7_1_2_1 (capEnd (by decide)))

private lemma row_2_7_1 : certified 48698440329 43986442176 [23, 29, 43] := branch (takeCase row_2_7_1_1 (takeCase row_2_7_1_2 (capEnd (by decide))))

private lemma row_2_7_2_1_1 : certified 552191614890531 540153509921280 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_2_1 : certified 19041090168639 18005116997376 [29, 43] := branch (takeCase row_2_7_2_1_1 (capEnd (by decide)))

private lemma row_2_7_2 : certified 827873485593 750213208224 [23, 29, 43] := branch (takeCase row_2_7_2_1 (capEnd (by decide)))

private lemma row_2_7_3_1_1 : certified 9387257453139027 9184369126348800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_3_1 : certified 323698532866863 306145637544960 [29, 43] := branch (takeCase row_2_7_3_1_1 (capEnd (by decide)))

private lemma row_2_7_3 : certified 14073849255081 12756068231040 [23, 29, 43] := branch (takeCase row_2_7_3_1 (capEnd (by decide)))

private lemma row_2_7 : certified 2864614137 2443691232 [17, 23, 29, 43] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1_1_1 : certified 357300456693873 348372623511360 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_8_1_1_2 : certified 10361713244122317 10114418502613152 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_8_1_1 : certified 12320705403237 11612420783712 [29, 43] := branch (takeCase row_2_8_1_1_1 (takeCase row_2_8_1_1_2 (capEnd (by decide))))

private lemma row_2_8_1_2_1 : certified 8217910503959079 8027085866740920 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_8_1_2 : certified 283376224274451 267569528891364 [29, 43] := branch (takeCase row_2_8_1_2_1 (capEnd (by decide)))

private lemma row_2_8_1 : certified 535682843619 483850865988 [23, 29, 43] := branch (takeCase row_2_8_1_1 (takeCase row_2_8_1_2 (capEnd (by decide))))

private lemma row_2_8_2_1_1 : certified 6074107763795841 5941688634332640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_8_2_1 : certified 209451991855029 198056287811088 [29, 43] := branch (takeCase row_2_8_2_1_1 (capEnd (by decide)))

private lemma row_2_8_2 : certified 9106608341523 8252345325462 [23, 29, 43] := branch (takeCase row_2_8_2_1 (capEnd (by decide)))

private lemma row_2_8 : certified 31510755507 26880603666 [17, 23, 29, 43] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1_1_1 : certified 3930305023632603 3832098860102400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_9_1_1 : certified 135527759435607 127736628670080 [29, 43] := branch (takeCase row_2_9_1_1_1 (capEnd (by decide)))

private lemma row_2_9_1 : certified 5892511279809 5322359527920 [23, 29, 43] := branch (takeCase row_2_9_1_1 (capEnd (by decide)))

private lemma row_2_9 : certified 346618310577 295686640440 [17, 23, 29, 43] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2 : certified 147 114 [11, 17, 23, 29, 43] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (capEnd (by decide)))))))))))

private lemma row_3_1_1_1_1 : certified 128346141 124416000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 31636540567 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 123791106875983 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_1_2 : certified 3722038089 3612211200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 683104819523 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 329461181403227 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_1_3 : certified 107939104581 104758272000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 50088862347487 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 38293478319055063 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_1_4 : certified 3130234032849 3037994035200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1168265152322603 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_1_5 : certified 90776786952621 88101831168000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1004768891685607 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_1_6 : certified 2632526821626009 2554953108019200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_1 : certified 4425729 4147200 [29, 43] := branch (takeCase row_3_1_1_1_1 (takeCase row_3_1_1_1_2 (takeCase row_3_1_1_1_3 (takeCase row_3_1_1_1_4 (takeCase row_3_1_1_1_5 (takeCase row_3_1_1_1_6 (capEnd (by decide))))))))

private lemma row_3_1_1_2_1 : certified 2951961243 2866752000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2_2 : certified 85606876047 83231366400 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2_3 : certified 2482599405363 2413805184000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2_4 : certified 71995382755527 70000445894400 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_2_5 : certified 2087866099910283 2030013026496000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_2 : certified 101791767 95558400 [29, 43] := branch (takeCase row_3_1_1_2_1 (takeCase row_3_1_1_2_2 (takeCase row_3_1_1_2_3 (takeCase row_3_1_1_2_4 (takeCase row_3_1_1_2_5 (capEnd (by decide)))))))

private lemma row_3_1_1_3_1 : certified 67895108589 65940480000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 11077044419623 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 13453221961375327 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3_2 : certified 1968958149081 1914471936000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 382605731987987 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3_3 : certified 57099786323349 55521884160000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 13235208629253103 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3_4 : certified 1655893803377121 1610136838656000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_3 : certified 2341210641 2198016000 [29, 43] := branch (takeCase row_3_1_1_3_1 (takeCase row_3_1_1_3_2 (takeCase row_3_1_1_3_3 (takeCase row_3_1_1_3_4 (capEnd (by decide))))))

private lemma row_3_1_1_4_1 : certified 1561587497547 1516636224000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 494460412313201 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4_2 : certified 45286037428863 44033005036800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 6650032735808869 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4_3 : certified 1313295085437027 1277007700608000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_4 : certified 53847844743 50554540800 [29, 43] := branch (takeCase row_3_1_1_4_1 (takeCase row_3_1_1_4_2 (takeCase row_3_1_1_4_3 (capEnd (by decide)))))

private lemma row_3_1_1_5_1 : certified 35916512443581 34882638336000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5_2 : certified 1041578860863849 1012759266355200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 1238500429089 1162754611200 [29, 43] := branch (takeCase row_3_1_1_5_1 (takeCase row_3_1_1_5_2 (capEnd (by decide))))

private lemma row_3_1_1_6_1 : certified 826079786202363 802300686912000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_6 : certified 28485509869047 26743356230400 [29, 43] := branch (takeCase row_3_1_1_6_1 (capEnd (by decide)))

private lemma row_3_1_1 : certified 192423 172800 [23, 29, 43] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase row_3_1_1_6 (capEnd (by decide))))))))

private lemma row_3_1_2_1_1 : certified 2181884397 2121984000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 503686810151 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 210316547963999 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_2_1_2 : certified 63274647513 61608268800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 36628246272019 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 13626943981692331 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_1_3 : certified 1834964777877 1786710528000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 851045409468911 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_1_4 : certified 53213978558433 51814676044800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 25722347287668859 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_1_5 : certified 1543205378194557 1502625676032000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_1 : certified 75237393 70732800 [29, 43] := branch (takeCase row_3_1_2_1_1 (takeCase row_3_1_2_1_2 (takeCase row_3_1_2_1_3 (takeCase row_3_1_2_1_4 (takeCase row_3_1_2_1_5 (capEnd (by decide)))))))

private lemma row_3_1_2_2_1 : certified 50183341131 48894048000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2_2 : certified 1455316892799 1419557193600 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2_3 : certified 42204189891171 41168788416000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2_4 : certified 1223921506843959 1193896493865600 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_2 : certified 1730460039 1629801600 [29, 43] := branch (takeCase row_3_1_2_2_1 (takeCase row_3_1_2_2_2 (takeCase row_3_1_2_2_3 (takeCase row_3_1_2_2_4 (capEnd (by decide))))))

private lemma row_3_1_2_3_1 : certified 1154216846013 1124651520000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 521708953972919 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3_2 : certified 33472288534377 32652382464000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 15833510550973411 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3_3 : certified 970696367496933 946956579840000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 39800580897 37488384000 [29, 43] := branch (takeCase row_3_1_2_3_1 (takeCase row_3_1_2_3_2 (takeCase row_3_1_2_3_3 (capEnd (by decide)))))

private lemma row_3_1_2_4_1 : certified 26546987458299 25867073376000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 4244878627193953 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4_2 : certified 769862636290671 751007363683200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_4 : certified 915413360631 862235779200 [29, 43] := branch (takeCase row_3_1_2_4_1 (takeCase row_3_1_2_4_2 (capEnd (by decide))))

private lemma row_3_1_2_5_1 : certified 610580711540877 594942776064000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_5 : certified 21054507294513 19831425868800 [29, 43] := branch (takeCase row_3_1_2_5_1 (capEnd (by decide)))

private lemma row_3_1_2 : certified 3271191 2947200 [23, 29, 43] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase row_3_1_2_5 (capEnd (by decide)))))))

private lemma row_3_1_3_1_1 : certified 37092034749 36080640000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_3_1_2 : certified 1075669007721 1047541248000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_1_3 : certified 31194401223909 30379898880000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_1_4 : certified 904637635493361 881018270208000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_1 : certified 1279035681 1202688000 [29, 43] := branch (takeCase row_3_1_3_1_1 (takeCase row_3_1_3_1_2 (takeCase row_3_1_3_1_3 (takeCase row_3_1_3_1_4 (capEnd (by decide))))))

private lemma row_3_1_3_2_1 : certified 853116799227 831358080000 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2_2 : certified 24740387177583 24137096256000 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2_3 : certified 717471228149907 700003503360000 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_2 : certified 29417820663 27711936000 [29, 43] := branch (takeCase row_3_1_3_2_1 (takeCase row_3_1_3_2_2 (takeCase row_3_1_3_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_3_1 : certified 19621686382221 19122739200000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3_2 : certified 569028905084409 555196861440000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_3 : certified 676609875249 637424640000 [29, 43] := branch (takeCase row_3_1_3_3_1 (takeCase row_3_1_3_3_2 (capEnd (by decide))))

private lemma row_3_1_3_4_1 : certified 451298786791083 439824504960000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_4 : certified 15562027130727 14660816832000 [29, 43] := branch (takeCase row_3_1_3_4_1 (capEnd (by decide)))

private lemma row_3_1_3_5_1 : certified 10379872096194909 10115965117440000 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_5 : certified 357926624006721 337198837248000 [29, 43] := branch (takeCase row_3_1_3_5_1 (capEnd (by decide)))

private lemma row_3_1_3 : certified 55610247 50112000 [23, 29, 43] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase row_3_1_3_4 (takeCase row_3_1_3_5 (capEnd (by decide)))))))

private lemma row_3_1_4_1_1 : certified 630564590733 613377792000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 160475298789959 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_4_1_2 : certified 18286373131257 17808401894400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 7152453031189171 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_1_3 : certified 530304820806453 516464100864000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_1 : certified 21743606577 20445926400 [29, 43] := branch (takeCase row_3_1_4_1_1 (takeCase row_3_1_4_1_2 (takeCase row_3_1_4_1_3 (capEnd (by decide)))))

private lemma row_3_1_4_2_1 : certified 14502985586859 14133246624000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2_2 : certified 420586582018911 410335260316800 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_2 : certified 500102951271 471108220800 [29, 43] := branch (takeCase row_3_1_4_2_1 (takeCase row_3_1_4_2_2 (capEnd (by decide))))

private lemma row_3_1_4_3_1 : certified 333568668497757 325090229760000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_3_2 : certified 9673491386434953 9438453004032000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_3 : certified 11502367879233 10836340992000 [29, 43] := branch (takeCase row_3_1_4_3_1 (takeCase row_3_1_4_3_2 (capEnd (by decide))))

private lemma row_3_1_4_4_1 : certified 7672079375448411 7477100841888000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_4 : certified 264554461222359 249236694729600 [29, 43] := branch (takeCase row_3_1_4_4_1 (capEnd (by decide)))

private lemma row_3_1_4 : certified 945374199 851913600 [23, 29, 43] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase row_3_1_4_3 (takeCase row_3_1_4_4 (capEnd (by decide))))))

private lemma row_3_1_5_1_1 : certified 10719598042461 10427429376000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_1_2 : certified 310868343231369 302743032883200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_1_3 : certified 9015181953709701 8779895534592000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_1 : certified 369641311809 347580979200 [29, 43] := branch (takeCase row_3_1_5_1_1 (takeCase row_3_1_5_1_2 (takeCase row_3_1_5_1_3 (capEnd (by decide)))))

private lemma row_3_1_5_2_1 : certified 246550754976603 240265351872000 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_2_2 : certified 7149971894321487 6975704049350400 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_2 : certified 8501750171607 8008845062400 [29, 43] := branch (takeCase row_3_1_5_2_1 (takeCase row_3_1_5_2_2 (capEnd (by decide))))

private lemma row_3_1_5_3_1 : certified 5670667364461869 5526537569280000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_3 : certified 195540253946961 184217918976000 [29, 43] := branch (takeCase row_3_1_5_3_1 (capEnd (by decide)))

private lemma row_3_1_5 : certified 16071361383 14482540800 [23, 29, 43] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (takeCase row_3_1_5_3 (capEnd (by decide)))))

private lemma row_3_1_6_1_1 : certified 182233166721837 177266306304000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 53059373988925031 (by decide)) (capEnd (by decide))))

private lemma row_3_1_6_1_2 : certified 5284761834933273 5146631759692800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6_1 : certified 6283902300753 5908876876800 [29, 43] := branch (takeCase row_3_1_6_1_1 (takeCase row_3_1_6_1_2 (capEnd (by decide))))

private lemma row_3_1_6_2_1 : certified 4191362834602251 4084511141088000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6_2 : certified 144529752917319 136150371369600 [29, 43] := branch (takeCase row_3_1_6_2_1 (capEnd (by decide)))

private lemma row_3_1_6 : certified 273213143511 246203203200 [23, 29, 43] := branch (takeCase row_3_1_6_1 (takeCase row_3_1_6_2 (capEnd (by decide))))

private lemma row_3_1_7_1_1 : certified 3097963834271229 3013527214080000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_3_1_7_1 : certified 106826339112801 100450907136000 [29, 43] := branch (takeCase row_3_1_7_1_1 (capEnd (by decide)))

private lemma row_3_1_7 : certified 4644623439687 4185454464000 [23, 29, 43] := branch (takeCase row_3_1_7_1 (capEnd (by decide)))

private lemma row_3_1 : certified 11319 9600 [17, 23, 29, 43] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (capEnd (by decide)))))))))

private lemma row_3_2_1_1_1 : certified 1411807551 1378944000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))))

private lemma row_3_2_1_1_2 : certified 40942418979 40035340800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_1_3 : certified 1187330150391 1161070848000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_1_4 : certified 34432574361339 33671100556800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_1_5 : certified 998544656478831 976461962112000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_1 : certified 48683019 45964800 [29, 43] := branch (takeCase row_3_2_1_1_1 (takeCase row_3_2_1_1_2 (takeCase row_3_2_1_1_3 (takeCase row_3_2_1_1_4 (takeCase row_3_2_1_1_5 (capEnd (by decide)))))))

private lemma row_3_2_1_2_1 : certified 32471573673 31773168000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2_2 : certified 941675636517 922480977600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2_3 : certified 27308593458993 26753007456000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2_4 : certified 791949210310797 775838275329600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_2 : certified 1119709437 1059105600 [29, 43] := branch (takeCase row_3_2_1_2_1 (takeCase row_3_2_1_2_2 (takeCase row_3_2_1_2_3 (takeCase row_3_2_1_2_4 (capEnd (by decide))))))

private lemma row_3_2_1_3_1 : certified 746846194479 730840320000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3_2 : certified 21658539639891 21218730624000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3_3 : certified 628097649556839 615367549440000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_3 : certified 25753317051 24361344000 [29, 43] := branch (takeCase row_3_2_1_3_1 (takeCase row_3_2_1_3_2 (takeCase row_3_2_1_3_3 (capEnd (by decide)))))

private lemma row_3_2_1_4_1 : certified 17177462473017 16809384816000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4_2 : certified 498146411717493 488032472491200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_4 : certified 592326292173 560312827200 [29, 43] := branch (takeCase row_3_2_1_4_1 (takeCase row_3_2_1_4_2 (capEnd (by decide))))

private lemma row_3_2_1_5_1 : certified 395081636879391 386615908224000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_5_2 : certified 11457367469502339 11224748535436800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_5 : certified 13623504719979 12887196940800 [29, 43] := branch (takeCase row_3_2_1_5_1 (takeCase row_3_2_1_5_2 (capEnd (by decide))))

private lemma row_3_2_1_6_1 : certified 9086877648225993 8892165946608000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_6 : certified 313340608559517 296405531553600 [29, 43] := branch (takeCase row_3_2_1_6_1 (capEnd (by decide)))

private lemma row_3_2_1 : certified 2116653 1915200 [23, 29, 43] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase row_3_2_1_5 (takeCase row_3_2_1_6 (capEnd (by decide))))))))

private lemma row_3_2_2_1_1 : certified 24000728367 23518656000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_2_1_2 : certified 696021122643 682824979200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_1_3 : certified 20184612556647 19802708352000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_1_4 : certified 585353764142763 574279326163200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_1 : certified 827611323 783955200 [29, 43] := branch (takeCase row_3_2_2_1_1 (takeCase row_3_2_2_1_2 (takeCase row_3_2_2_1_3 (takeCase row_3_2_2_1_4 (capEnd (by decide))))))

private lemma row_3_2_2_2_1 : certified 552016752441 541909032000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2_2 : certified 16008485820789 15733425562400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2_3 : certified 464246088802881 456287404944000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_2 : certified 19035060429 18063634400 [29, 43] := branch (takeCase row_3_2_2_2_1 (takeCase row_3_2_2_2_2 (takeCase row_3_2_2_2_3 (capEnd (by decide)))))

private lemma row_3_2_2_3_1 : certified 12696385306143 12464887680000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3_2 : certified 368195173878147 361897238976000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_3_3 : certified 10677660042466263 10495435426560000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_3 : certified 437806389867 415496256000 [29, 43] := branch (takeCase row_3_2_2_3_1 (takeCase row_3_2_2_3_2 (takeCase row_3_2_2_3_3 (capEnd (by decide)))))

private lemma row_3_2_2_4_1 : certified 292016862041289 286693396584000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_4_2 : certified 8468488999197381 8323664947488800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_4 : certified 10069546966941 9556446552800 [29, 43] := branch (takeCase row_3_2_2_4_1 (takeCase row_3_2_2_4_2 (capEnd (by decide))))

private lemma row_3_2_2_5_1 : certified 6716387826949647 6593949101376000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_5 : certified 231599580239643 219798303379200 [29, 43] := branch (takeCase row_3_2_2_5_1 (capEnd (by decide)))

private lemma row_3_2_2 : certified 35983101 32664800 [23, 29, 43] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase row_3_2_2_4 (takeCase row_3_2_2_5 (capEnd (by decide)))))))

private lemma row_3_2_3_1_1 : certified 408012382239 399893760000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_3_1_2 : certified 11832359084931 11610248832000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_1_3 : certified 343138413462999 336710545920000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_1_4 : certified 9951013990426971 9764619161472000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_1 : certified 14069392491 13329792000 [29, 43] := branch (takeCase row_3_2_3_1_1 (takeCase row_3_2_3_1_2 (takeCase row_3_2_3_1_3 (takeCase row_3_2_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_3_2_1 : certified 9384284791497 9214218720000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2_2 : certified 272144258953413 267519483504000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_2_3 : certified 7892183509648977 7758372162240000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_2 : certified 323596027293 307140624000 [29, 43] := branch (takeCase row_3_2_3_2_1 (takeCase row_3_2_3_2_2 (takeCase row_3_2_3_2_3 (capEnd (by decide)))))

private lemma row_3_2_3_3_1 : certified 215838550204431 211943692800000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_3_2 : certified 6259317955928499 6153431880960000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_3 : certified 7442708627739 7064789760000 [29, 43] := branch (takeCase row_3_2_3_3_1 (takeCase row_3_2_3_3_2 (capEnd (by decide))))

private lemma row_3_2_3_4_1 : certified 4964286654701913 4874721596640000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_4 : certified 171182298437997 162490719888000 [29, 43] := branch (takeCase row_3_2_3_4_1 (capEnd (by decide)))

private lemma row_3_2_3 : certified 611712717 555408000 [23, 29, 43] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase row_3_2_3_3 (takeCase row_3_2_3_4 (capEnd (by decide))))))

private lemma row_3_2_4_1_1 : certified 6936210498063 6798270528000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_1_2 : certified 201150104443827 197376454329600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_1_3 : certified 5833353028870983 5724143784576000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_1 : certified 239179672347 226609017600 [29, 43] := branch (takeCase row_3_2_4_1_1 (takeCase row_3_2_4_1_2 (takeCase row_3_2_4_1_3 (capEnd (by decide)))))

private lemma row_3_2_4_2_1 : certified 159532841455449 156643483416000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_2_2 : certified 4626452402208021 4547882468511200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_2 : certified 5501132463981 5221449447200 [29, 43] := branch (takeCase row_3_2_4_2_1 (takeCase row_3_2_4_2_2 (capEnd (by decide))))

private lemma row_3_2_4_3_1 : certified 3669255353475327 3603083379840000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_3 : certified 126526046671563 120102779328000 [29, 43] := branch (takeCase row_3_2_4_3_1 (capEnd (by decide)))

private lemma row_3_2_4 : certified 10399116189 9442042400 [23, 29, 43] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase row_3_2_4_3 (capEnd (by decide)))))

private lemma row_3_2_5_1_1 : certified 117915578467071 115570675584000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_5_1_2 : certified 3419551775545059 3355401947788800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5_1 : certified 4066054429899 3852355852800 [29, 43] := branch (takeCase row_3_2_5_1_1 (takeCase row_3_2_5_1_2 (capEnd (by decide))))

private lemma row_3_2_5_2_1 : certified 2712058304742633 2662940983248000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5_2 : certified 93519251887677 88764699441600 [29, 43] := branch (takeCase row_3_2_5_2_1 (capEnd (by decide)))

private lemma row_3_2_5 : certified 176784975213 160514827200 [23, 29, 43] := branch (takeCase row_3_2_5_1 (takeCase row_3_2_5_2 (capEnd (by decide))))

private lemma row_3_2_6_1_1 : certified 2004564833940207 1964701561536000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_6_1 : certified 69122925308283 65490052051200 [29, 43] := branch (takeCase row_3_2_6_1_1 (capEnd (by decide)))

private lemma row_3_2_6 : certified 3005344578621 2728752168800 [23, 29, 43] := branch (takeCase row_3_2_6_1 (capEnd (by decide)))

private lemma row_3_2 : certified 124509 106400 [17, 23, 29, 43] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (capEnd (by decide))))))))

private lemma row_3_3_1_1_1 : certified 15529883061 15178752000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_3_1_1_2 : certified 450366608769 440689766400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_1_3 : certified 13060631654301 12780509184000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_1_4 : certified 378758317974729 370635272294400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_1_5 : certified 10983991221267141 10748423402496000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_1 : certified 535513209 505958400 [29, 43] := branch (takeCase row_3_3_1_1_1 (takeCase row_3_3_1_1_2 (takeCase row_3_3_1_1_3 (takeCase row_3_3_1_1_4 (takeCase row_3_3_1_1_5 (capEnd (by decide)))))))

private lemma row_3_3_1_2_1 : certified 357187310403 349743744000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2_2 : certified 10358432001687 10154226700800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2_3 : certified 300394528048923 294484232448000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_2_4 : certified 8711441313418767 8540054399116800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_2 : certified 12316803807 11658124800 [29, 43] := branch (takeCase row_3_3_1_2_1 (takeCase row_3_3_1_2_2 (takeCase row_3_3_1_2_3 (takeCase row_3_3_1_2_4 (capEnd (by decide))))))

private lemma row_3_3_1_3_1 : certified 8215308139269 8044738560000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3_2 : certified 238243936038801 233565576192000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3_3 : certified 6909074145125229 6773669867520000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_3 : certified 283286487561 268157952000 [29, 43] := branch (takeCase row_3_3_1_3_1 (takeCase row_3_3_1_3_2 (takeCase row_3_3_1_3_3 (capEnd (by decide)))))

private lemma row_3_3_1_4_1 : certified 188952087203187 185029619328000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_4_2 : certified 5479610528892423 5372026614489600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_4 : certified 6515589213903 6167653977600 [29, 43] := branch (takeCase row_3_3_1_4_1 (takeCase row_3_3_1_4_2 (capEnd (by decide))))

private lemma row_3_3_1_5_1 : certified 4345898005673301 4255681876992000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_5 : certified 149858551919769 141856062566400 [29, 43] := branch (takeCase row_3_3_1_5_1 (capEnd (by decide)))

private lemma row_3_3_1 : certified 23283183 21081600 [23, 29, 43] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase row_3_3_1_4 (takeCase row_3_3_1_5 (capEnd (by decide)))))))

private lemma row_3_3_2_1_1 : certified 264008012037 258882048000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_2_1_2 : certified 7656232349073 7516208793600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_1_3 : certified 222030738123117 217978684416000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_1_4 : certified 6438891405570393 6321390477465600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_1 : certified 9103724553 8629401600 [29, 43] := branch (takeCase row_3_3_2_1_1 (takeCase row_3_3_2_1_2 (takeCase row_3_3_2_1_3 (takeCase row_3_3_2_1_4 (capEnd (by decide))))))

private lemma row_3_3_2_2_1 : certified 6072184276851 5965073856000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_2_2_2 : certified 176093344028679 173185977619200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2_3 : certified 5106706976831691 5022592186752000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_2 : certified 209385664719 198835795200 [29, 43] := branch (takeCase row_3_3_2_2_1 (takeCase row_3_3_2_2_2 (takeCase row_3_3_2_2_3 (capEnd (by decide)))))

private lemma row_3_3_2_3_1 : certified 139660238367573 137207485440000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_3_2 : certified 4050146912659617 3983590660608000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_3 : certified 4815870288537 4573582848000 [29, 43] := branch (takeCase row_3_3_2_3_1 (takeCase row_3_3_2_3_2 (capEnd (by decide))))

private lemma row_3_3_2_4_1 : certified 3212185482454179 3155782951872000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_4 : certified 110765016636351 105192765062400 [29, 43] := branch (takeCase row_3_3_2_4_1 (capEnd (by decide)))

private lemma row_3_3_2 : certified 395814111 359558400 [23, 29, 43] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase row_3_3_2_3 (takeCase row_3_3_2_4 (capEnd (by decide))))))

private lemma row_3_3_3_1_1 : certified 4488136204629 4401838080000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_3_1_2 : certified 130155949934241 127800032256000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_1_3 : certified 3774522548092989 3706347663360000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_1 : certified 154763317401 146727936000 [29, 43] := branch (takeCase row_3_3_3_1_1 (takeCase row_3_3_3_1_2 (takeCase row_3_3_3_1_3 (capEnd (by decide)))))

private lemma row_3_3_3_2_1 : certified 103227132706467 101425685760000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_2_2 : certified 2993586848487543 2944725743232000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_2 : certified 3559556300223 3380856192000 [29, 43] := branch (takeCase row_3_3_3_2_1 (takeCase row_3_3_3_2_2 (capEnd (by decide))))

private lemma row_3_3_3_3_1 : certified 2374224052248741 2332974182400000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_3 : certified 81869794905129 77765806080000 [29, 43] := branch (takeCase row_3_3_3_3_1 (capEnd (by decide)))

private lemma row_3_3_3 : certified 6728839887 6113664000 [23, 29, 43] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase row_3_3_3_3 (capEnd (by decide)))))

private lemma row_3_3_4_1_1 : certified 76298315478693 74832090624000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_4_1_2 : certified 2212651148882097 2172625031116800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4_1 : certified 2630976395817 2494403020800 [29, 43] := branch (takeCase row_3_3_4_1_1 (takeCase row_3_3_4_1_2 (capEnd (by decide))))

private lemma row_3_3_4_2_1 : certified 1754861256009939 1724256088128000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4_2 : certified 60512457103791 57475202937600 [29, 43] := branch (takeCase row_3_3_4_2_1 (capEnd (by decide)))

private lemma row_3_3_4 : certified 114390278079 103933459200 [23, 29, 43] := branch (takeCase row_3_3_4_1 (takeCase row_3_3_4_2 (capEnd (by decide))))

private lemma row_3_3_5_1_1 : certified 1297071363137781 1272146383872000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_5_1 : certified 44726598728889 42404879462400 [29, 43] := branch (takeCase row_3_3_5_1_1 (capEnd (by decide)))

private lemma row_3_3_5 : certified 1944634727343 1766869977600 [23, 29, 43] := branch (takeCase row_3_3_5_1 (capEnd (by decide)))

private lemma row_3_3 : certified 1369599 1171200 [17, 23, 29, 43] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (capEnd (by decide)))))))

private lemma row_3_4_1_1_1 : certified 170828713671 166976640000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_1_2 : certified 4954032696459 4847888448000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_1_3 : certified 143666948197311 140594330880000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_1_4 : certified 4166341497722019 4077241161408000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_1 : certified 5890645299 5565888000 [29, 43] := branch (takeCase row_3_4_1_1_1 (takeCase row_3_4_1_1_2 (takeCase row_3_4_1_1_3 (takeCase row_3_4_1_1_4 (capEnd (by decide))))))

private lemma row_3_4_1_2_1 : certified 3929060414433 3847420080000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_2_2 : certified 113942752018557 111703429656000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2_3 : certified 3304339808538153 3239527707360000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_2 : certified 135484841877 128247336000 [29, 43] := branch (takeCase row_3_4_1_2_1 (takeCase row_3_4_1_2_2 (takeCase row_3_4_1_2_3 (capEnd (by decide)))))

private lemma row_3_4_1_3_1 : certified 90368389531959 88497619200000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_3_2 : certified 2620683296426811 2569380877440000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_3 : certified 3116151363171 2949920640000 [29, 43] := branch (takeCase row_3_4_1_3_1 (takeCase row_3_4_1_3_2 (capEnd (by decide))))

private lemma row_3_4_1_4_1 : certified 2078472959235057 2035452198960000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_4 : certified 71671481352933 67848406632000 [29, 43] := branch (takeCase row_3_4_1_4_1 (capEnd (by decide)))

private lemma row_3_4_1 : certified 256115013 231912000 [23, 29, 43] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase row_3_4_1_4 (capEnd (by decide))))))

private lemma row_3_4_2_1_1 : certified 2904088132407 2847879360000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_2_1_2 : certified 84218555839803 82683430752000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_1_3 : certified 2442338119354287 2397914421120000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_1 : certified 100140970083 94929312000 [29, 43] := branch (takeCase row_3_4_2_1_1 (takeCase row_3_4_2_1_2 (takeCase row_3_4_2_1_3 (capEnd (by decide)))))

private lemma row_3_4_2_2_1 : certified 66794027045361 65619886920000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2_2 : certified 1937026784315469 1905164050244000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 2303242311909 2187329564000 [29, 43] := branch (takeCase row_3_4_2_2_1 (takeCase row_3_4_2_2_2 (capEnd (by decide))))

private lemma row_3_4_2_3_1 : certified 1536262622043303 1509376060800000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_3 : certified 52974573173907 50312535360000 [29, 43] := branch (takeCase row_3_4_2_3_1 (capEnd (by decide)))

private lemma row_3_4_2 : certified 4353955221 3955388000 [23, 29, 43] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase row_3_4_2_3 (capEnd (by decide)))))

private lemma row_3_4_3_1_1 : certified 49369498250919 48423225600000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_3_1_2 : certified 1431715449276651 1405887649920000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3_1 : certified 1702396491411 1614107520000 [29, 43] := branch (takeCase row_3_4_3_1_1 (takeCase row_3_4_3_1_2 (capEnd (by decide))))

private lemma row_3_4_3_2_1 : certified 1135498459771137 1115751823200000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3_2 : certified 39155119302453 37191727440000 [29, 43] := branch (takeCase row_3_4_3_2_1 (capEnd (by decide)))

private lemma row_3_4_3 : certified 74017238757 67254480000 [23, 29, 43] := branch (takeCase row_3_4_3_1 (takeCase row_3_4_3_2 (capEnd (by decide))))

private lemma row_3_4_4_1_1 : certified 839281470265623 823204111680000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_4_1 : certified 28940740353987 27440137056000 [29, 43] := branch (takeCase row_3_4_4_1_1 (capEnd (by decide)))

private lemma row_3_4_4 : certified 1258293058869 1143339044000 [23, 29, 43] := branch (takeCase row_3_4_4_1 (capEnd (by decide)))

private lemma row_3_4 : certified 15065589 12884000 [17, 23, 29, 43] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (capEnd (by decide))))))

private lemma row_3_5_1_1_1 : certified 1879115850381 1836753408000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_5_1_1_2 : certified 54494359661049 53327073945600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_1_3 : certified 1580336430170421 1546546369536000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_1 : certified 64797098289 61225113600 [29, 43] := branch (takeCase row_3_5_1_1_1 (takeCase row_3_5_1_1_2 (takeCase row_3_5_1_1_3 (capEnd (by decide)))))

private lemma row_3_5_1_2_1 : certified 43219664558763 42321859776000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2_2 : certified 1253370272204127 1228744662163200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 1490333260647 1410728659200 [29, 43] := branch (takeCase row_3_5_1_2_1 (takeCase row_3_5_1_2_2 (capEnd (by decide))))

private lemma row_3_5_1_3_1 : certified 994052284851549 973479306240000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_3 : certified 34277664994881 32449310208000 [29, 43] := branch (takeCase row_3_5_1_3_1 (capEnd (by decide)))

private lemma row_3_5_1 : certified 2817265143 2551046400 [23, 29, 43] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase row_3_5_1_3 (capEnd (by decide)))))

private lemma row_3_5_2_1_1 : certified 31944969456477 31326849792000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_2_1_2 : certified 926404114237833 909522872294400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2_1 : certified 1101550670913 1044228326400 [29, 43] := branch (takeCase row_3_5_2_1_1 (takeCase row_3_5_2_1_2 (capEnd (by decide))))

private lemma row_3_5_2_2_1 : certified 734734297498971 721822830624000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2_2 : certified 25335665430999 24060761020800 [29, 43] := branch (takeCase row_3_5_2_2_1 (capEnd (by decide)))

private lemma row_3_5_2 : certified 47893507431 43509513600 [23, 29, 43] := branch (takeCase row_3_5_2_1 (takeCase row_3_5_2_2 (capEnd (by decide))))

private lemma row_3_5_3_1_1 : certified 543064480760109 532658488320000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_3_1 : certified 18726361405521 17755282944000 [29, 43] := branch (takeCase row_3_5_3_1_1 (capEnd (by decide)))

private lemma row_3_5_3 : certified 814189626327 739803456000 [23, 29, 43] := branch (takeCase row_3_5_3_1 (capEnd (by decide)))

private lemma row_3_5_4_1_1 : certified 9232096172921853 9055296343296000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_4_1 : certified 318348143893857 301843211443200 [29, 43] := branch (takeCase row_3_5_4_1_1 (capEnd (by decide)))

private lemma row_3_5_4 : certified 13841223647559 12576800476800 [23, 29, 43] := branch (takeCase row_3_5_4_1 (capEnd (by decide)))

private lemma row_3_5 : certified 165721479 141724800 [17, 23, 29, 43] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1_1 : certified 20670274354191 20204297856000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_6_1_1_2 : certified 599437956271539 586598114419200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_1 : certified 712768081179 673476595200 [29, 43] := branch (takeCase row_3_6_1_1_1 (takeCase row_3_6_1_1_2 (capEnd (by decide))))

private lemma row_3_6_1_2_1 : certified 475416310146393 465540696432000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_2 : certified 16393665867117 15518023214400 [29, 43] := branch (takeCase row_3_6_1_2_1 (capEnd (by decide)))

private lemma row_3_6_1_3_1 : certified 10934575133367039 10708277863680000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_3 : certified 377054314943691 356942595456000 [29, 43] := branch (takeCase row_3_6_1_3_1 (capEnd (by decide)))

private lemma row_3_6_1 : certified 30989916573 28061524800 [23, 29, 43] := branch (takeCase row_3_6_1_1 (takeCase row_3_6_1_2 (takeCase row_3_6_1_3 (capEnd (by decide)))))

private lemma row_3_6_2_1_1 : certified 351394664021247 344595524544000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_2_1_2 : certified 10190445256616163 10004756729260800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_2_1 : certified 12117057380043 11486517484800 [29, 43] := branch (takeCase row_3_6_2_1_1 (takeCase row_3_6_2_1_2 (capEnd (by decide))))

private lemma row_3_6_2_2_1 : certified 8082077272488681 7940055211368000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_2_2 : certified 278692319740989 264668507045600 [29, 43] := branch (takeCase row_3_6_2_2_1 (capEnd (by decide)))

private lemma row_3_6_2 : certified 526828581741 478604895200 [23, 29, 43] := branch (takeCase row_3_6_2_1 (takeCase row_3_6_2_2 (capEnd (by decide))))

private lemma row_3_6_3_1_1 : certified 5973709288361199 5859246378240000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_3_1 : certified 205989975460731 195308212608000 [29, 43] := branch (takeCase row_3_6_3_1_1 (capEnd (by decide)))

private lemma row_3_6_3 : certified 8956085889597 8137842192000 [23, 29, 43] := branch (takeCase row_3_6_3_1 (capEnd (by decide)))

private lemma row_3_6 : certified 1822936269 1558973600 [17, 23, 29, 43] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1_1_1 : certified 227373017896101 222247286784000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_7_1_1_2 : certified 6593817518986929 6452579559628800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_7_1_1 : certified 7840448892969 7408242892800 [29, 43] := branch (takeCase row_3_7_1_1_1 (takeCase row_3_7_1_1_2 (capEnd (by decide))))

private lemma row_3_7_1_2_1 : certified 5229579411610323 5120947899648000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_7_1_2 : certified 180330324538287 170698263321600 [29, 43] := branch (takeCase row_3_7_1_2_1 (capEnd (by decide)))

private lemma row_3_7_1 : certified 340889082303 308676787200 [23, 29, 43] := branch (takeCase row_3_7_1_1 (takeCase row_3_7_1_2 (capEnd (by decide))))

private lemma row_3_7_2_1_1 : certified 3865341304233717 3790550946816000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_7_2_1 : certified 133287631180473 126351698227200 [29, 43] := branch (takeCase row_3_7_2_1_1 (capEnd (by decide)))

private lemma row_3_7_2 : certified 5795114399151 5264654092800 [23, 29, 43] := branch (takeCase row_3_7_2_1 (capEnd (by decide)))

private lemma row_3_7 : certified 20052298959 17148710400 [17, 23, 29, 43] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1_1_1 : certified 2501103196857111 2444720164992000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_8_1_1 : certified 86244937822659 81490672166400 [29, 43] := branch (takeCase row_3_8_1_1_1 (capEnd (by decide)))

private lemma row_3_8_1 : certified 3749779905333 3395444673600 [23, 29, 43] := branch (takeCase row_3_8_1_1 (capEnd (by decide)))

private lemma row_3_8 : certified 220575288549 188635815200 [17, 23, 29, 43] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3 : certified 1029 800 [11, 17, 23, 29, 43] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (capEnd (by decide))))))))))

private lemma row_4_1_1_1_1 : certified 898422987 871223040 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 132064523761 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 55374288189049 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))))

private lemma row_4_1_1_1_2 : certified 26054266623 25294508928 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 13750624953317 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 22767673980193421 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_1_3 : certified 755573732067 733569799680 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 383703548417641 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_1_4 : certified 21911638229943 21273553231488 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 6370360576870973 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_1_5 : certified 635437508668347 616933072753920 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_1 : certified 30980103 29040768 [29, 43] := branch (takeCase row_4_1_1_1_1 (takeCase row_4_1_1_1_2 (takeCase row_4_1_1_1_3 (takeCase row_4_1_1_1_4 (takeCase row_4_1_1_1_5 (capEnd (by decide)))))))

private lemma row_4_1_1_2_1 : certified 20663728701 20074430880 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2_2 : certified 599248132329 582827643216 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2_3 : certified 17378195837541 16902670800960 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2_4 : certified 503967679288689 490178122375536 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_2 : certified 712542369 669147696 [29, 43] := branch (takeCase row_4_1_1_2_1 (takeCase row_4_1_1_2_2 (takeCase row_4_1_1_2_3 (takeCase row_4_1_1_2_4 (capEnd (by decide))))))

private lemma row_4_1_1_3_1 : certified 475265760123 461748211200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 56089495089889 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3_2 : certified 13782707043567 13406089731840 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 5081364534611861 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3_3 : certified 399698504263443 388791993830400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_3 : certified 16388474487 15391607040 [29, 43] := branch (takeCase row_4_1_1_3_1 (takeCase row_4_1_1_3_2 (takeCase row_4_1_1_3_3 (capEnd (by decide)))))

private lemma row_4_1_1_4_1 : certified 10931112482829 10620245158560 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 6676653935882183 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4_2 : certified 317002262002041 308341117770192 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_4_3 : certified 9193065598059189 8942246423507520 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_4 : certified 376934913201 354008171952 [29, 43] := branch (takeCase row_4_1_1_4_1 (takeCase row_4_1_1_4_2 (takeCase row_4_1_1_4_3 (capEnd (by decide)))))

private lemma row_4_1_1_5_1 : certified 251415587105067 244265674947840 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_5_2 : certified 7291052026046943 7091846762652288 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_5 : certified 8669503003623 8142189164928 [29, 43] := branch (takeCase row_4_1_1_5_1 (takeCase row_4_1_1_5_2 (capEnd (by decide))))

private lemma row_4_1_1_6_1 : certified 5782558503416541 5618110560101280 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_6 : certified 199398569083329 187270352003376 [29, 43] := branch (takeCase row_4_1_1_6_1 (capEnd (by decide)))

private lemma row_4_1_1 : certified 1346961 1210032 [23, 29, 43] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase row_4_1_1_5 (takeCase row_4_1_1_6 (capEnd (by decide))))))))

private lemma row_4_1_2_1_1 : certified 15273190779 14859192960 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 5377631428193 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 6693457629418217 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_2_1_2 : certified 442922532591 431411902272 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 138823140563989 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_1_3 : certified 12844753445139 12511440472320 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 7009676904415193 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_1_4 : certified 372497849909031 362832269003712 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_1_5 : certified 10802437647361899 10522136296414080 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_1 : certified 526661751 495306432 [29, 43] := branch (takeCase row_4_1_2_1_1 (takeCase row_4_1_2_1_2 (takeCase row_4_1_2_1_3 (takeCase row_4_1_2_1_4 (takeCase row_4_1_2_1_5 (capEnd (by decide)))))))

private lemma row_4_1_2_2_1 : certified 351283387917 342380571120 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2_2 : certified 10187218249593 9940449248184 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2_3 : certified 295429329238197 288284440883040 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_2_4 : certified 8567450547907713 8360260198293864 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_2 : certified 12113220273 11412685704 [29, 43] := branch (takeCase row_4_1_2_2_1 (takeCase row_4_1_2_2_2 (takeCase row_4_1_2_2_3 (takeCase row_4_1_2_2_4 (capEnd (by decide))))))

private lemma row_4_1_2_3_1 : certified 8079517922091 7875372268800 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1295390086507217 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3_2 : certified 234306019740639 228648308204160 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 52851257463224773 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3_3 : certified 6794874572478531 6631063450329600 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_3 : certified 278604066279 262512408960 [29, 43] := branch (takeCase row_4_1_2_3_1 (takeCase row_4_1_2_3_2 (takeCase row_4_1_2_3_3 (capEnd (by decide)))))

private lemma row_4_1_2_4_1 : certified 185828912208093 181134181315440 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 103190956174565239 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_4_2 : certified 5389038454034697 5258929064191608 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_4 : certified 6407893524417 6037806043848 [29, 43] := branch (takeCase row_4_1_2_4_1 (takeCase row_4_1_2_4_2 (capEnd (by decide))))

private lemma row_4_1_2_5_1 : certified 4274064980786139 4166086789388160 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_5 : certified 147381551061591 138869559646272 [29, 43] := branch (takeCase row_4_1_2_5_1 (capEnd (by decide)))

private lemma row_4_1_2 : certified 22898337 20637768 [23, 29, 43] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase row_4_1_2_4 (takeCase row_4_1_2_5 (capEnd (by decide)))))))

private lemma row_4_1_3_1_1 : certified 259644243243 252654681600 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_3_1_2 : certified 7529683054047 7335407589120 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_1_3 : certified 218360808567363 212735241907200 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_1_4 : certified 6332463448453527 6169330437131520 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_1 : certified 8953249767 8421822720 [29, 43] := branch (takeCase row_4_1_3_1_1 (takeCase row_4_1_3_1_2 (takeCase row_4_1_3_1_3 (takeCase row_4_1_3_1_4 (capEnd (by decide))))))

private lemma row_4_1_3_2_1 : certified 5971817594589 5821584955200 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_3_2_2 : certified 173182710243081 169020016532640 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2_3 : certified 5022298597049349 4901774532278400 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_2 : certified 205924744641 194052831840 [29, 43] := branch (takeCase row_4_1_3_2_1 (takeCase row_4_1_3_2_2 (takeCase row_4_1_3_2_3 (capEnd (by decide)))))

private lemma row_4_1_3_3_1 : certified 137351804675547 133906981248000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_3_2 : certified 3983202335590863 3887766022233600 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_3 : certified 4736269126743 4463566041600 [29, 43] := branch (takeCase row_4_1_3_3_1 (takeCase row_4_1_3_3_2 (capEnd (by decide))))

private lemma row_4_1_3_4_1 : certified 3159091507537581 3079871095982400 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_4 : certified 108934189915089 102662369866080 [29, 43] := branch (takeCase row_4_1_3_4_1 (capEnd (by decide)))

private lemma row_4_1_3 : certified 389271729 350909280 [23, 29, 43] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (takeCase row_4_1_3_4 (capEnd (by decide))))))

private lemma row_4_1_4_1_1 : certified 4413952135131 4295177988480 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 2466262025622977 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_4_1_2 : certified 128004611918799 124703334265536 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 26907245179496053 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_1_3 : certified 3712133745645171 3616539866300160 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_1 : certified 152205246039 143172599616 [29, 43] := branch (takeCase row_4_1_4_1_1 (takeCase row_4_1_4_1_2 (takeCase row_4_1_4_1_3 (capEnd (by decide)))))

private lemma row_4_1_4_2_1 : certified 101520899108013 98968059484560 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2_2 : certified 2944106074132377 2873372660368392 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 3500720658897 3298935316152 [29, 43] := branch (takeCase row_4_1_4_2_1 (takeCase row_4_1_4_2_2 (capEnd (by decide))))

private lemma row_4_1_4_3_1 : certified 2334980679484299 2276444333894400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_3 : certified 80516575154631 75881477796480 [29, 43] := branch (takeCase row_4_1_4_3_1 (capEnd (by decide)))

private lemma row_4_1_4 : certified 6617619393 5965524984 [23, 29, 43] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase row_4_1_4_3 (capEnd (by decide)))))

private lemma row_4_1_5_1_1 : certified 75037186297227 73018074205440 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_5_1_2 : certified 2176078402619583 2119958087764608 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5_1 : certified 2587489182663 2433935806848 [29, 43] := branch (takeCase row_4_1_5_1_1 (takeCase row_4_1_5_1_2 (capEnd (by decide))))

private lemma row_4_1_5_2_1 : certified 1725855284836221 1682458126483680 [43] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5_2 : certified 59512251201249 56081937549456 [29, 43] := branch (takeCase row_4_1_5_2_1 (capEnd (by decide)))

private lemma row_4_1_5 : certified 112499529681 101413991952 [23, 29, 43] := branch (takeCase row_4_1_5_1 (takeCase row_4_1_5_2 (capEnd (by decide))))

private lemma row_4_1_6_1_1 : certified 1275632167052859 1241307309893760 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_6_1 : certified 43987316105271 41376910329792 [29, 43] := branch (takeCase row_4_1_6_1_1 (capEnd (by decide)))

private lemma row_4_1_6 : certified 1912492004577 1724037930408 [23, 29, 43] := branch (takeCase row_4_1_6_1 (capEnd (by decide)))

private lemma row_4_1 : certified 79233 67224 [17, 23, 29, 43] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (capEnd (by decide))))))))

private lemma row_4_2_1_1_1 : certified 9882652857 9656055360 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_2_1_1_2 : certified 286596932853 280347473952 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_1_3 : certified 8311311052737 8130398613120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_1_4 : certified 241028020529373 235781881648992 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_1_5 : certified 6989812595351817 6837674889689280 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_1 : certified 340781133 321868512 [29, 43] := branch (takeCase row_4_2_1_1_1 (takeCase row_4_2_1_1_2 (takeCase row_4_2_1_1_3 (takeCase row_4_2_1_1_4 (takeCase row_4_2_1_1_5 (capEnd (by decide)))))))

private lemma row_4_2_1_2_1 : certified 227301015711 222491608920 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2_2 : certified 6591729455619 6459673045644 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2_3 : certified 191160154212951 187337934710640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2_4 : certified 5543644472175579 5432807522995524 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_2 : certified 7837966059 7416386964 [29, 43] := branch (takeCase row_4_2_1_2_1 (takeCase row_4_2_1_2_2 (takeCase row_4_2_1_2_3 (takeCase row_4_2_1_2_4 (capEnd (by decide))))))

private lemma row_4_2_1_3_1 : certified 5227923361353 5117709340800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_3_2 : certified 151609777479237 148584161194560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3_3 : certified 4396683546897873 4309111264953600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_3 : certified 180273219357 170590311360 [29, 43] := branch (takeCase row_4_2_1_3_1 (takeCase row_4_2_1_3_2 (takeCase row_4_2_1_3_3 (capEnd (by decide)))))

private lemma row_4_2_1_4_1 : certified 120242237311119 117707717174040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_4_2 : certified 3487024882022451 3417447388619628 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_4 : certified 4146284045211 3923590572468 [29, 43] := branch (takeCase row_4_2_1_4_1 (takeCase row_4_2_1_4_2 (capEnd (by decide))))

private lemma row_4_2_1_5_1 : certified 2765571458155737 2707277897338560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_5 : certified 95364533039853 90242596577952 [29, 43] := branch (takeCase row_4_2_1_5_1 (capEnd (by decide)))

private lemma row_4_2_1 : certified 14816571 13411188 [23, 29, 43] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (takeCase row_4_2_1_5 (capEnd (by decide)))))))

private lemma row_4_2_2_1_1 : certified 168005098569 164689388640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_1_2 : certified 4872147858501 4781481916848 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_1_3 : certified 141292287896529 138668465234880 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_1_4 : certified 4097476348999341 4021390981457808 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_1 : certified 5793279261 5489646288 [29, 43] := branch (takeCase row_4_2_2_1_1 (takeCase row_4_2_2_1_2 (takeCase row_4_2_2_1_3 (takeCase row_4_2_2_1_4 (capEnd (by decide))))))

private lemma row_4_2_2_2_1 : certified 3864117267087 3794717996580 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_2_2 : certified 112059400745523 110173312500706 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2_3 : certified 3249722621620167 3195152553120360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_2 : certified 133245423003 126490599886 [29, 43] := branch (takeCase row_4_2_2_2_1 (takeCase row_4_2_2_2_2 (takeCase row_4_2_2_2_3 (capEnd (by decide)))))

private lemma row_4_2_2_3_1 : certified 88874697143001 87285375979200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_3_2 : certified 2577366217147029 2534185415929440 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_3 : certified 3064644729069 2909512532640 [29, 43] := branch (takeCase row_4_2_2_3_1 (takeCase row_4_2_2_3_2 (capEnd (by decide))))

private lemma row_4_2_2_4_1 : certified 2044118034289023 2007570509579460 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_4 : certified 70486828768587 66919016985982 [29, 43] := branch (takeCase row_4_2_2_4_1 (capEnd (by decide)))

private lemma row_4_2_2 : certified 251881707 228735262 [23, 29, 43] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase row_4_2_2_4 (capEnd (by decide))))))

private lemma row_4_2_3_1_1 : certified 2856086675673 2800256054400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_3_1_2 : certified 82826513594517 81300767446080 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_1_3 : certified 2401968894240993 2357815597804800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_1 : certified 98485747437 93341868480 [29, 43] := branch (takeCase row_4_2_3_1_1 (takeCase row_4_2_3_1_2 (takeCase row_4_2_3_1_3 (capEnd (by decide)))))

private lemma row_4_2_3_2_1 : certified 65689993540479 64522566586800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2_2 : certified 1905009812673891 1873305183236760 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 2265172191051 2150752219560 [29, 43] := branch (takeCase row_4_2_3_2_1 (takeCase row_4_2_3_2_2 (capEnd (by decide))))

private lemma row_4_2_3_3_1 : certified 1510869851431017 1484135708832000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_3 : certified 52098960394173 49471190294400 [29, 43] := branch (takeCase row_4_2_3_3_1 (capEnd (by decide)))

private lemma row_4_2_3 : certified 4281989019 3889244520 [23, 29, 43] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase row_4_2_3_3 (capEnd (by decide)))))

private lemma row_4_2_4_1_1 : certified 48553473486441 47604889372320 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_4_1_2 : certified 1408050731106789 1382128621443024 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4_1 : certified 1674257706429 1586829645744 [29, 43] := branch (takeCase row_4_2_4_1_1 (takeCase row_4_2_4_1_2 (capEnd (by decide))))

private lemma row_4_2_4_2_1 : certified 1116729890188143 1096895992620540 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4_2 : certified 38507927247867 36563199754018 [29, 43] := branch (takeCase row_4_2_4_2_1 (capEnd (by decide)))

private lemma row_4_2_4 : certified 72793813323 66117901906 [23, 29, 43] := branch (takeCase row_4_2_4_1 (takeCase row_4_2_4_2 (capEnd (by decide))))

private lemma row_4_2_5_1_1 : certified 825409049269497 809283655776960 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_5_1 : certified 28462381009293 26976121859232 [29, 43] := branch (takeCase row_4_2_5_1_1 (capEnd (by decide)))

private lemma row_4_2_5 : certified 1237494826491 1124005077468 [23, 29, 43] := branch (takeCase row_4_2_5_1 (capEnd (by decide)))

private lemma row_4_2 : certified 871563 745066 [17, 23, 29, 43] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (capEnd (by decide)))))))

private lemma row_4_3_1_1_1 : certified 108709181427 106289210880 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_3_1_1_2 : certified 3152566261383 3085930089216 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_1_3 : certified 91424421580107 89495515560960 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_1_4 : certified 2651308225823103 2595373494241536 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_1 : certified 3748592463 3542973696 [29, 43] := branch (takeCase row_4_3_1_1_1 (takeCase row_4_3_1_1_2 (takeCase row_4_3_1_1_3 (takeCase row_4_3_1_1_4 (capEnd (by decide))))))

private lemma row_4_3_1_2_1 : certified 2500311172821 2449080567360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2_2 : certified 72509024011809 71104972472352 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2_3 : certified 2102761696342461 2062125837717120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_2 : certified 86217626649 81636018912 [29, 43] := branch (takeCase row_4_3_1_2_1 (takeCase row_4_3_1_2_2 (takeCase row_4_3_1_2_3 (capEnd (by decide)))))

private lemma row_4_3_1_3_1 : certified 57507156974883 56333281766400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3_2 : certified 1667707552271607 1635542947284480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_3 : certified 1983005412927 1877776058880 [29, 43] := branch (takeCase row_4_3_1_3_1 (takeCase row_4_3_1_3_2 (capEnd (by decide))))

private lemma row_4_3_1_4_1 : certified 1322664610422309 1295669909344320 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_4 : certified 45609124497321 43188996978144 [29, 43] := branch (takeCase row_4_3_1_4_1 (capEnd (by decide)))

private lemma row_4_3_1 : certified 162982281 147623904 [23, 29, 43] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase row_4_3_1_4 (capEnd (by decide))))))

private lemma row_4_3_2_1_1 : certified 1848056084259 1812821541120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_2_1_2 : certified 53593626443511 52632252077184 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_1_3 : certified 1554215166861819 1526395737623040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_1 : certified 63726071871 60427384704 [29, 43] := branch (takeCase row_4_3_2_1_1 (takeCase row_4_3_2_1_2 (takeCase row_4_3_2_1_3 (capEnd (by decide)))))

private lemma row_4_3_2_2_1 : certified 42505289937957 41770429676640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2_2 : certified 1232653408200753 1212734808278448 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 1465699653033 1392347655888 [29, 43] := branch (takeCase row_4_3_2_2_1 (takeCase row_4_3_2_2_2 (capEnd (by decide))))

private lemma row_4_3_2_3_1 : certified 977621668573011 960795416793600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_3 : certified 33711092019759 32026513893120 [29, 43] := branch (takeCase row_4_3_2_3_1 (capEnd (by decide)))

private lemma row_4_3_2 : certified 2770698777 2517807696 [23, 29, 43] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase row_4_3_2_3 (capEnd (by decide)))))

private lemma row_4_3_3_1_1 : certified 31416953432403 30823871155200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_3_1_2 : certified 911091649539687 894919725872640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3_1 : certified 1083343221807 1027462371840 [29, 43] := branch (takeCase row_4_3_3_1_1 (takeCase row_4_3_3_1_2 (capEnd (by decide))))

private lemma row_4_3_3_2_1 : certified 722589928945269 710233364534400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3_2 : certified 24916894101561 23674445484480 [29, 43] := branch (takeCase row_4_3_3_2_1 (capEnd (by decide)))

private lemma row_4_3_3 : certified 47101879209 42810932160 [23, 29, 43] := branch (takeCase row_4_3_3_1 (takeCase row_4_3_3_2 (capEnd (by decide))))

private lemma row_4_3_4_1_1 : certified 534088208350851 524011714594560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_4_1 : certified 18416834770719 17467057153152 [29, 43] := branch (takeCase row_4_3_4_1_1 (capEnd (by decide)))

private lemma row_4_3_4 : certified 800731946553 727794048048 [23, 29, 43] := branch (takeCase row_4_3_4_1 (capEnd (by decide)))

private lemma row_4_3_5_1_1 : certified 9079499541964467 8908205053063680 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_5_1 : certified 313086191102223 296940168435456 [29, 43] := branch (takeCase row_4_3_5_1_1 (capEnd (by decide)))

private lemma row_4_3_5 : certified 13612443091401 12372507018144 [23, 29, 43] := branch (takeCase row_4_3_5_1 (capEnd (by decide)))

private lemma row_4_3 : certified 9587193 8201328 [17, 23, 29, 43] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1_1 : certified 1195800995697 1169253921600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_4_1_1_2 : certified 34678228875213 33947338857120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_1_3 : certified 1005668637381177 984511801987200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_1 : certified 41234517093 38975130720 [29, 43] := branch (takeCase row_4_4_1_1_1 (takeCase row_4_4_1_1_2 (takeCase row_4_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_4_1_2_1 : certified 27503422901031 26941559110200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2_2 : certified 797599264129899 782203266166140 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 948393893139 898051970340 [29, 43] := branch (takeCase row_4_4_1_2_1 (takeCase row_4_4_1_2_2 (capEnd (by decide))))

private lemma row_4_4_1_3_1 : certified 632578726723713 619704578448000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_3 : certified 21813059542197 20656819281600 [29, 43] := branch (takeCase row_4_4_1_3_1 (capEnd (by decide)))

private lemma row_4_4_1 : certified 1792805091 1623963780 [23, 29, 43] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase row_4_4_1_3 (capEnd (by decide)))))

private lemma row_4_4_2_1_1 : certified 20328616926849 19942275218400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_2_1_2 : certified 589529890878621 578990723840880 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_1 : certified 700986790581 664742507280 [29, 43] := branch (takeCase row_4_4_2_1_1 (takeCase row_4_4_2_1_2 (capEnd (by decide))))

private lemma row_4_4_2_2_1 : certified 467558189317527 459503258157300 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_2 : certified 16122696183363 15316775271910 [29, 43] := branch (takeCase row_4_4_2_2_1 (capEnd (by decide)))

private lemma row_4_4_2_3_1 : certified 10753838354303121 10569405865752000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_3 : certified 370822012217349 352313528858400 [29, 43] := branch (takeCase row_4_4_2_3_1 (capEnd (by decide)))

private lemma row_4_4_2 : certified 30477686547 27697604470 [23, 29, 43] := branch (takeCase row_4_4_2_1 (takeCase row_4_4_2_2 (takeCase row_4_4_2_3 (capEnd (by decide)))))

private lemma row_4_4_3_1_1 : certified 345586487756433 339083637264000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_3_1_2 : certified 10022008144936557 9844728268564800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_3_1 : certified 11916775439877 11302787908800 [29, 43] := branch (takeCase row_4_4_3_1_1 (takeCase row_4_4_3_1_2 (capEnd (by decide))))

private lemma row_4_4_3_2_1 : certified 7948489218397959 7813052141958000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_3_2 : certified 274085835117171 260435071398600 [29, 43] := branch (takeCase row_4_4_3_2_1 (capEnd (by decide)))

private lemma row_4_4_3 : certified 518120671299 470949496200 [23, 29, 43] := branch (takeCase row_4_4_3_1 (takeCase row_4_4_3_2 (capEnd (by decide))))

private lemma row_4_4_4_1_1 : certified 5874970291859361 5764486792039200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_4_1 : certified 202585182477909 192149559734640 [29, 43] := branch (takeCase row_4_4_4_1_1 (capEnd (by decide)))

private lemma row_4_4_4 : certified 8808051412083 8006231655610 [23, 29, 43] := branch (takeCase row_4_4_4_1 (capEnd (by decide)))

private lemma row_4_4 : certified 105459123 90220210 [17, 23, 29, 43] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1_1 : certified 13153810952667 12861865739520 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_5_1_1_2 : certified 381460517627343 373422835304064 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_1_3 : certified 11062355011192947 10829690952675840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_1 : certified 453579688023 428728857984 [29, 43] := branch (takeCase row_4_5_1_1_1 (takeCase row_4_5_1_1_2 (takeCase row_4_5_1_1_3 (capEnd (by decide)))))

private lemma row_4_5_1_2_1 : certified 302537651911341 296358823081440 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_2_2 : certified 8773591905428889 8604284496797808 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_2 : certified 10432332824529 9878627436048 [29, 43] := branch (takeCase row_4_5_1_2_1 (takeCase row_4_5_1_2_2 (capEnd (by decide))))

private lemma row_4_5_1_3_1 : certified 6958365993960843 6816788841945600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_3 : certified 239943654964167 227226294731520 [29, 43] := branch (takeCase row_4_5_1_3_1 (capEnd (by decide)))

private lemma row_4_5_1 : certified 19720856001 17863702416 [23, 29, 43] := branch (takeCase row_4_5_1_1 (takeCase row_4_5_1_2 (takeCase row_4_5_1_3 (capEnd (by decide)))))

private lemma row_4_5_2_1_1 : certified 223614786195339 219366265668480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_5_2_1_2 : certified 6484828799664831 6368933913241536 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_2_1 : certified 7710854696391 7312208855616 [29, 43] := branch (takeCase row_4_5_2_1_1 (takeCase row_4_5_2_1_2 (capEnd (by decide))))

private lemma row_4_5_2_2_1 : certified 5143140082492797 5054564371444560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_2_2 : certified 177349658016993 168485479048152 [29, 43] := branch (takeCase row_4_5_2_2_1 (capEnd (by decide)))

private lemma row_4_5_2 : certified 335254552017 304675368984 [23, 29, 43] := branch (takeCase row_4_5_2_1 (takeCase row_4_5_2_2 (capEnd (by decide))))

private lemma row_4_5_3_1_1 : certified 3801451365320763 3729941064460800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_3_1 : certified 131084529838647 124331368815360 [29, 43] := branch (takeCase row_4_5_3_1_1 (capEnd (by decide)))

private lemma row_4_5_3 : certified 5699327384289 5180473700640 [23, 29, 43] := branch (takeCase row_4_5_3_1 (capEnd (by decide)))

private lemma row_4_5 : certified 1160050353 992427912 [17, 23, 29, 43] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1_1_1 : certified 144691920479337 141480595736640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_6_1_1_2 : certified 4196065693900773 4107653296220448 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_6_1_1 : certified 4989376568253 4716019857888 [29, 43] := branch (takeCase row_4_6_1_1_1 (takeCase row_4_6_1_1_2 (capEnd (by decide))))

private lemma row_4_6_1_2_1 : certified 3327914171024751 3259948726765080 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_6_1_2 : certified 114755661069819 108664957558836 [29, 43] := branch (takeCase row_4_6_1_2_1 (capEnd (by decide)))

private lemma row_4_6_1 : certified 216929416011 196500827412 [23, 29, 43] := branch (takeCase row_4_6_1_1 (takeCase row_4_6_1_2 (capEnd (by decide))))

private lemma row_4_6_2_1_1 : certified 2459762648148729 2413030160619360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_6_2_1 : certified 84819401660301 80434338687312 [29, 43] := branch (takeCase row_4_6_2_1_1 (capEnd (by decide)))

private lemma row_4_6_2 : certified 3687800072187 3351430778638 [23, 29, 43] := branch (takeCase row_4_6_2_1 (capEnd (by decide)))

private lemma row_4_6 : certified 12760553883 10916712634 [17, 23, 29, 43] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1_1_1 : certified 1591611125272707 1556286625704960 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_7_1_1 : certified 54883142250783 51876220856832 [29, 43] := branch (takeCase row_4_7_1_1_1 (capEnd (by decide)))

private lemma row_4_7_1 : certified 2386223576121 2161509202368 [23, 29, 43] := branch (takeCase row_4_7_1_1 (capEnd (by decide)))

private lemma row_4_7 : certified 140366092713 120083844576 [17, 23, 29, 43] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4 : certified 7203 5602 [11, 17, 23, 29, 43] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (capEnd (by decide)))))))))

private lemma row_5_1_1_1_1 : certified 6288960909 6098872320 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_1_1_2 : certified 182379866361 177070593024 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_1_3 : certified 5289016124469 5135250493440 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_1_4 : certified 153381467609601 148922467605504 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_1_5 : certified 4448062560678429 4318751763855360 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_1 : certified 216860721 203295744 [29, 43] := branch (takeCase row_5_1_1_1_1 (takeCase row_5_1_1_1_2 (takeCase row_5_1_1_1_3 (takeCase row_5_1_1_1_4 (takeCase row_5_1_1_1_5 (capEnd (by decide)))))))

private lemma row_5_1_1_2_1 : certified 144646100907 140528183040 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (takeCase (fun _ => quick 903 (by decide)) (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2_2 : certified 4194736926303 4080001580928 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (takeCase (fun _ => quick 903 (by decide)) (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2_3 : certified 121647370862787 118324730119680 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (takeCase (fun _ => quick 903 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2_4 : certified 3527773755020823 3431421857743488 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_2 : certified 4987796583 4684272768 [29, 43] := branch (takeCase row_5_1_1_2_1 (takeCase row_5_1_1_2_2 (takeCase row_5_1_1_2_3 (takeCase row_5_1_1_2_4 (capEnd (by decide))))))

private lemma row_5_1_1_3_1 : certified 3326860320861 3232402329600 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_3_2 : certified 96478949304969 93847414302720 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3_3 : certified 2797889529844101 2721682761523200 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_3 : certified 114719321409 107746744320 [29, 43] := branch (takeCase row_5_1_1_3_1 (takeCase row_5_1_1_3_2 (takeCase row_5_1_1_3_3 (capEnd (by decide)))))

private lemma row_5_1_1_4_1 : certified 76517787379803 74345507700480 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_4_2 : certified 2219015834014287 2158497906903936 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_4 : certified 2638544392407 2478183590016 [29, 43] := branch (takeCase row_5_1_1_4_1 (takeCase row_5_1_1_4_2 (capEnd (by decide))))

private lemma row_5_1_1_5_1 : certified 1759909109735469 1709946931230720 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_5 : certified 60686521025361 56998231041024 [29, 43] := branch (takeCase row_5_1_1_5_1 (capEnd (by decide)))

private lemma row_5_1_1 : certified 9428727 8470656 [23, 29, 43] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase row_5_1_1_5 (capEnd (by decide)))))))

private lemma row_5_1_2_1_1 : certified 106912335453 104019655680 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_2_1_2 : certified 3100457728137 3020037336576 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_1_3 : certified 89913274115973 87584550082560 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_1_4 : certified 2607484949363217 2539955419716096 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_1 : certified 3686632257 3467321856 [29, 43] := branch (takeCase row_5_1_2_1_1 (takeCase row_5_1_2_1_2 (takeCase row_5_1_2_1_3 (takeCase row_5_1_2_1_4 (capEnd (by decide))))))

private lemma row_5_1_2_2_1 : certified 2458983715419 2396786232960 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (takeCase (fun _ => quick 903 (by decide)) (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_2_2 : certified 71310527747151 69586693630272 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (takeCase (fun _ => quick 903 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2_3 : certified 2068005304667379 2018094008152320 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_2 : certified 84792541911 79892874432 [29, 43] := branch (takeCase row_5_1_2_2_1 (takeCase row_5_1_2_2_2 (takeCase row_5_1_2_2_3 (capEnd (by decide)))))

private lemma row_5_1_2_3_1 : certified 56556625454637 55130417510400 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3_2 : certified 1640142138184473 1600619788385280 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 1950228463953 1837680583680 [29, 43] := branch (takeCase row_5_1_2_3_1 (takeCase row_5_1_2_3_2 (capEnd (by decide))))

private lemma row_5_1_2_4_1 : certified 1300802385456651 1268003936891520 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_4 : certified 44855254670919 42266797896384 [29, 43] := branch (takeCase row_5_1_2_4_1 (capEnd (by decide)))

private lemma row_5_1_2 : certified 160288359 144471744 [23, 29, 43] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase row_5_1_2_4 (capEnd (by decide))))))

private lemma row_5_1_3_1_1 : certified 1817509702701 1768672972800 [43] := branch (takeCase (fun _ => quick 41151 (by decide)) (takeCase (fun _ => quick 3741 (by decide)) (takeCase (fun _ => quick 41151 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_3_1_2 : certified 52707781378329 51350471976960 [43] := branch (takeCase (fun _ => quick 41151 (by decide)) (takeCase (fun _ => quick 3741 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_1_3 : certified 1528525659971541 1489222643097600 [43] := branch (takeCase (fun _ => quick 41151 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_1 : certified 62672748369 58955765760 [29, 43] := branch (takeCase row_5_1_3_1_1 (takeCase row_5_1_3_1_2 (takeCase row_5_1_3_1_3 (capEnd (by decide)))))

private lemma row_5_1_3_2_1 : certified 41802723162123 40753173081600 [43] := branch (takeCase (fun _ => quick 288057 (by decide)) (takeCase (fun _ => quick 26187 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2_2 : certified 1212278971701567 1183200458469120 [43] := branch (takeCase (fun _ => quick 288057 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 1441473212487 1358439102720 [29, 43] := branch (takeCase row_5_1_3_2_1 (takeCase row_5_1_3_2_2 (capEnd (by decide))))

private lemma row_5_1_3_3_1 : certified 961462632728829 937396675584000 [43] := branch (takeCase (fun _ => quick 41151 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_3 : certified 33153883887201 31246555852800 [29, 43] := branch (takeCase row_5_1_3_3_1 (capEnd (by decide)))

private lemma row_5_1_3 : certified 2724902103 2456490240 [23, 29, 43] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase row_5_1_3_3 (capEnd (by decide)))))

private lemma row_5_1_4_1_1 : certified 30897664945917 30067779363840 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (takeCase (fun _ => quick 129 (by decide)) (capEnd (by decide))))

private lemma row_5_1_4_1_2 : certified 896032283431593 872967860863488 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4_1 : certified 1065436722273 1002259312128 [29, 43] := branch (takeCase row_5_1_4_1_1 (takeCase row_5_1_4_1_2 (capEnd (by decide))))

private lemma row_5_1_4_2_1 : certified 710646293756091 692811749508480 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4_2 : certified 24505044612279 23093724983616 [29, 43] := branch (takeCase row_5_1_4_2_1 (capEnd (by decide)))

private lemma row_5_1_4 : certified 46323335751 41760804672 [23, 29, 43] := branch (takeCase row_5_1_4_1 (takeCase row_5_1_4_2 (capEnd (by decide))))

private lemma row_5_1_5_1_1 : certified 525260304080589 511152588011520 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))

private lemma row_5_1_5_1 : certified 18112424278641 17038419600384 [29, 43] := branch (takeCase row_5_1_5_1_1 (capEnd (by decide)))

private lemma row_5_1_5 : certified 787496707767 709934150016 [23, 29, 43] := branch (takeCase row_5_1_5_1 (capEnd (by decide)))

private lemma row_5_1_6_1_1 : certified 8929425169370013 8689594335022080 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_5_1_6_1 : certified 307911212736897 289653144500736 [29, 43] := branch (takeCase row_5_1_6_1_1 (capEnd (by decide)))

private lemma row_5_1_6 : certified 13387444032039 12068881020864 [23, 29, 43] := branch (takeCase row_5_1_6_1 (capEnd (by decide)))

private lemma row_5_1 : certified 554631 470592 [17, 23, 29, 43] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1_1 : certified 69178569999 67595834880 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_5_2_1_1_2 : certified 2006178529971 1962532406016 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_1_3 : certified 58179177369159 56915692968960 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_1_4 : certified 1687196143705611 1650557349294336 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_1 : certified 2385467931 2253194496 [29, 43] := branch (takeCase row_5_2_1_1_1 (takeCase row_5_2_1_1_2 (takeCase row_5_2_1_1_3 (takeCase row_5_2_1_1_4 (capEnd (by decide))))))

private lemma row_5_2_1_2_1 : certified 1591107109977 1557520695360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2_2 : certified 46142106189333 45220017521952 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2_3 : certified 1338121079490657 1311432425493120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_2 : certified 54865762413 51917356512 [29, 43] := branch (takeCase row_5_2_1_2_1 (takeCase row_5_2_1_2_2 (takeCase row_5_2_1_2_3 (capEnd (by decide)))))

private lemma row_5_2_1_3_1 : certified 36595463529471 35825792486400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3_2 : certified 1061268442354659 1040142175188480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 1261912535499 1194193082880 [29, 43] := branch (takeCase row_5_2_1_3_1 (takeCase row_5_2_1_3_2 (capEnd (by decide))))

private lemma row_5_2_1_4_1 : certified 841695661177833 823996043680320 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_4 : certified 29023988316477 27466534789344 [29, 43] := branch (takeCase row_5_2_1_4_1 (capEnd (by decide)))

private lemma row_5_2_1 : certified 103715997 93883104 [23, 29, 43] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase row_5_2_1_4 (capEnd (by decide))))))

private lemma row_5_2_2_1_1 : certified 1176035689983 1152884517120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_2_1_2 : certified 34105035009507 33472080480384 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_1_3 : certified 989046015275703 970728763415040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_1 : certified 40552954827 38429483904 [29, 43] := branch (takeCase row_5_2_2_1_1 (takeCase row_5_2_2_1_2 (takeCase row_5_2_2_1_3 (capEnd (by decide)))))

private lemma row_5_2_2_2_1 : certified 27048820869609 26564380748640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2_2 : certified 784415805218661 771252521068848 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 932717961021 885479358288 [29, 43] := branch (takeCase row_5_2_2_2_1 (takeCase row_5_2_2_2_2 (capEnd (by decide))))

private lemma row_5_2_2_3_1 : certified 622122880001007 611028794073600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_3 : certified 21452513103483 20367626469120 [29, 43] := branch (takeCase row_5_2_2_3_1 (capEnd (by decide)))

private lemma row_5_2_2 : certified 1763171949 1601228496 [23, 29, 43] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase row_5_2_2_3 (capEnd (by decide)))))

private lemma row_5_2_3_1_1 : certified 19992606729711 19602792115200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_3_1_2 : certified 579785595161619 569134397744640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_1 : certified 689400232059 653426403840 [29, 43] := branch (takeCase row_5_2_3_1_1 (takeCase row_5_2_3_1_2 (capEnd (by decide))))

private lemma row_5_2_3_2_1 : certified 459829954783353 451681001654400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_2 : certified 15856205337357 15056033388480 [29, 43] := branch (takeCase row_5_2_3_2_1 (capEnd (by decide)))

private lemma row_5_2_3_3_1 : certified 10576088960017119 10389479821056000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_3 : certified 364692722759211 346315994035200 [29, 43] := branch (takeCase row_5_2_3_3_1 (capEnd (by decide)))

private lemma row_5_2_3 : certified 29973923133 27226100160 [23, 29, 43] := branch (takeCase row_5_2_3_1 (takeCase row_5_2_3_2 (takeCase row_5_2_3_3 (capEnd (by decide)))))

private lemma row_5_2_4_1_1 : certified 339874314405087 333251221282560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_4_1_2 : certified 9856355117747523 9675393791236992 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_4_1 : certified 11719803945003 11108374042752 [29, 43] := branch (takeCase row_5_2_4_1_1 (takeCase row_5_2_4_1_2 (capEnd (by decide))))

private lemma row_5_2_4_2_1 : certified 7817109231317001 7678663557052320 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_4_2 : certified 269555490735069 255955451901744 [29, 43] := branch (takeCase row_5_2_4_2_1 (capEnd (by decide)))

private lemma row_5_2_4 : certified 509556693261 462848918448 [23, 29, 43] := branch (takeCase row_5_2_4_1 (takeCase row_5_2_4_2 (capEnd (by decide))))

private lemma row_5_2_5_1_1 : certified 5777863344886479 5665274517127680 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_5_1 : certified 199236667065051 188842483904256 [29, 43] := branch (takeCase row_5_2_5_1_1 (capEnd (by decide)))

private lemma row_5_2_5 : certified 8662463785437 7868436829344 [23, 29, 43] := branch (takeCase row_5_2_5_1 (capEnd (by decide)))

private lemma row_5_2 : certified 6100941 5215728 [17, 23, 29, 43] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1_1 : certified 760964269989 744062423040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_3_1_1_2 : certified 22067963829681 21602612348928 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_1_3 : certified 639970951060749 626500560199680 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_1 : certified 26240147241 24802080768 [29, 43] := branch (takeCase row_5_3_1_1_1 (takeCase row_5_3_1_1_2 (takeCase row_5_3_1_1_3 (capEnd (by decide)))))

private lemma row_5_3_1_2_1 : certified 17502178209747 17144438330880 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2_2 : certified 507563168082663 497760192873216 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 603523386543 571481277696 [29, 43] := branch (takeCase row_5_3_1_2_1 (takeCase row_5_3_1_2_2 (capEnd (by decide))))

private lemma row_5_3_1_3_1 : certified 402550098824181 394353084211200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_3 : certified 13881037890489 13145102807040 [29, 43] := branch (takeCase row_5_3_1_3_1 (capEnd (by decide)))

private lemma row_5_3_1_4_1 : certified 9258652272956163 9070151939458560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_4 : certified 319263871481247 302338397981952 [29, 43] := branch (takeCase row_5_3_1_4_1 (capEnd (by decide)))

private lemma row_5_3_1 : certified 1140875967 1033420032 [23, 29, 43] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase row_5_3_1_3 (takeCase row_5_3_1_4 (capEnd (by decide))))))

private lemma row_5_3_2_1_1 : certified 12936392589813 12690397992960 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_2_1_2 : certified 375155385104577 368444555062272 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_1_3 : certified 10879506168032733 10685315110072320 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_1 : certified 446082503097 423013266432 [29, 43] := branch (takeCase row_5_3_2_1_1 (takeCase row_5_3_2_1_2 (takeCase row_5_3_2_1_3 (capEnd (by decide)))))

private lemma row_5_3_2_2_1 : certified 297537029565699 292407920421120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_2_2 : certified 8628573857405271 8489576622893184 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_2 : certified 10259897571231 9746930680704 [29, 43] := branch (takeCase row_5_3_2_2_1 (takeCase row_5_3_2_2_2 (capEnd (by decide))))

private lemma row_5_3_2_3_1 : certified 6843351680011077 6725910936268800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_3 : certified 235977644138313 224197031208960 [29, 43] := branch (takeCase row_5_3_2_3_1 (capEnd (by decide)))

private lemma row_5_3_2 : certified 19394891439 17625552768 [23, 29, 43] := branch (takeCase row_5_3_2_1 (takeCase row_5_3_2_2 (takeCase row_5_3_2_3 (capEnd (by decide)))))

private lemma row_5_3_3_1_1 : certified 219918674026821 215778102681600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_3_1_2 : certified 6377641546777809 6264757581189120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_3_1 : certified 7583402552649 7192603422720 [29, 43] := branch (takeCase row_5_3_3_1_1 (takeCase row_5_3_3_1_2 (capEnd (by decide))))

private lemma row_5_3_3_2_1 : certified 5058129502616883 4971887115955200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_3_2 : certified 174418258710927 165729570531840 [29, 43] := branch (takeCase row_5_3_3_2_1 (capEnd (by decide)))

private lemma row_5_3_3 : certified 329713154463 299691809280 [23, 29, 43] := branch (takeCase row_5_3_3_1 (takeCase row_5_3_3_2 (capEnd (by decide))))

private lemma row_5_3_4_1_1 : certified 3738617458455957 3668269082388480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_4_1 : certified 128917843395033 122275636079616 [29, 43] := branch (takeCase row_5_3_4_1_1 (capEnd (by decide)))

private lemma row_5_3_4 : certified 5605123625871 5094818169984 [23, 29, 43] := branch (takeCase row_5_3_4_1 (capEnd (by decide)))

private lemma row_5_3 : certified 67110351 57412224 [17, 23, 29, 43] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1_1 : certified 8370606969879 8185194892800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_1_1_2 : certified 242747602126491 237643491720960 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_1_1_3 : certified 7039680461668239 6891934099737600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_1 : certified 288641619651 272839829760 [29, 43] := branch (takeCase row_5_4_1_1_1 (takeCase row_5_4_1_1_2 (takeCase row_5_4_1_1_3 (capEnd (by decide)))))

private lemma row_5_4_1_2_1 : certified 192523960307217 188600532321600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_1_2_2 : certified 5583194848909293 5475702121737120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_2 : certified 6638757251973 6286684410720 [29, 43] := branch (takeCase row_5_4_1_2_1 (takeCase row_5_4_1_2_2 (capEnd (by decide))))

private lemma row_5_4_1_3_1 : certified 4428051087065991 4338153293184000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_3 : certified 152691416795379 144605109772800 [29, 43] := branch (takeCase row_5_4_1_3_1 (capEnd (by decide)))

private lemma row_5_4_1 : certified 12549635637 11368326240 [23, 29, 43] := branch (takeCase row_5_4_1_1 (takeCase row_5_4_1_2 (takeCase row_5_4_1_3 (capEnd (by decide)))))

private lemma row_5_4_2_1_1 : certified 142300318487943 139603046227200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_2_1_2 : certified 4126709236150347 4053141775463040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_2_1 : certified 4906907534067 4653434874240 [29, 43] := branch (takeCase row_5_4_2_1_1 (takeCase row_5_4_2_1_2 (capEnd (by decide))))

private lemma row_5_4_2_2_1 : certified 3272907325222689 3216686856818400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_2_2 : certified 112858873283541 107222895227280 [29, 43] := branch (takeCase row_5_4_2_2_1 (capEnd (by decide)))

private lemma row_5_4_2 : certified 213343805829 193893119760 [23, 29, 43] := branch (takeCase row_5_4_2_1 (takeCase row_5_4_2_2 (capEnd (by decide))))

private lemma row_5_4_3_1_1 : certified 2419105414295031 2373706518912000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_3_1 : certified 83417428079139 79123550630400 [29, 43] := branch (takeCase row_5_4_3_1_1 (capEnd (by decide)))

private lemma row_5_4_3 : certified 3626844699093 3296814609600 [23, 29, 43] := branch (takeCase row_5_4_3_1 (capEnd (by decide)))

private lemma row_5_4 : certified 738213861 631573680 [17, 23, 29, 43] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1_1_1 : certified 92076676668669 90037652060160 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_5_1_1_2 : certified 2670223623391401 2614093164813312 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_5_1_1 : certified 3175057816161 3001255068672 [29, 43] := branch (takeCase row_5_5_1_1_1 (takeCase row_5_5_1_1_2 (capEnd (by decide))))

private lemma row_5_5_1_2_1 : certified 2117763563379387 2074617566219520 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_5_1_2 : certified 73026329771703 69153918873984 [29, 43] := branch (takeCase row_5_5_1_2_1 (capEnd (by decide)))

private lemma row_5_5_1 : certified 138045992007 125052294528 [23, 29, 43] := branch (takeCase row_5_5_1_1 (takeCase row_5_5_1_2 (capEnd (by decide))))

private lemma row_5_5_2_1_1 : certified 1565303503367373 1535642176803840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_5_2_1 : certified 53975982874737 51188072560128 [29, 43] := branch (takeCase row_5_5_2_1_1 (capEnd (by decide)))

private lemma row_5_5_2 : certified 2346781864119 2132836356672 [23, 29, 43] := branch (takeCase row_5_5_2_1 (capEnd (by decide)))

private lemma row_5_5 : certified 8120352471 6947349696 [17, 23, 29, 43] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1_1_1 : certified 1012843443355359 990414680901120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_6_1_1 : certified 34925635977771 33013822696704 [29, 43] := branch (takeCase row_5_6_1_1_1 (capEnd (by decide)))

private lemma row_5_6_1 : certified 1518505912077 1375575945696 [23, 29, 43] := branch (takeCase row_5_6_1_1 (capEnd (by decide)))

private lemma row_5_6 : certified 89323877181 76420885872 [17, 23, 29, 43] := branch (takeCase row_5_6_1 (capEnd (by decide)))

private lemma row_5_7_1_1_1 : certified 11141277876908949 10894561998151680 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_7_1_1 : certified 384181995755481 363152066605056 [29, 43] := branch (takeCase row_5_7_1_1_1 (capEnd (by decide)))

private lemma row_5_7_1 : certified 16703565032847 15131336108544 [23, 29, 43] := branch (takeCase row_5_7_1_1 (capEnd (by decide)))

private lemma row_5_7 : certified 982562648991 840629783808 [17, 23, 29, 43] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5 : certified 50421 39216 [11, 17, 23, 29, 43] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (capEnd (by decide)))))))))

private lemma row_6_1_1_1_1 : certified 44022726363 42692417280 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))))

private lemma row_6_1_1_1_2 : certified 1276659064527 1239503181696 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_1_3 : certified 37023112871283 35947015349760 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_1_4 : certified 1073670273267207 1042464868223616 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_1 : certified 1518025047 1423080576 [29, 43] := branch (takeCase row_6_1_1_1_1 (takeCase row_6_1_1_1_2 (takeCase row_6_1_1_1_3 (takeCase row_6_1_1_1_4 (capEnd (by decide))))))

private lemma row_6_1_1_2_1 : certified 1012522706349 983704448160 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2_2 : certified 29363158484121 28560219144912 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2_3 : certified 851531596039509 828279145350720 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_2 : certified 34914576081 32790148272 [29, 43] := branch (takeCase row_6_1_1_2_1 (takeCase row_6_1_1_2_2 (takeCase row_6_1_1_2_3 (capEnd (by decide)))))

private lemma row_6_1_1_3_1 : certified 23288022246027 22626981158400 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3_2 : certified 675352645134783 656936686298880 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 803035249863 754232705280 [29, 43] := branch (takeCase row_6_1_1_3_1 (takeCase row_6_1_1_3_2 (capEnd (by decide))))

private lemma row_6_1_1_4_1 : certified 535624511658621 520422345493920 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_4 : certified 18469810746849 17347411516464 [29, 43] := branch (takeCase row_6_1_1_4_1 (capEnd (by decide)))

private lemma row_6_1_1 : certified 66001089 59295024 [23, 29, 43] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase row_6_1_1_4 (capEnd (by decide))))))

private lemma row_6_1_2_1_1 : certified 748386348171 728142894720 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_2_1_2 : certified 21703204096959 21140415376704 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_1_3 : certified 629392918811811 613096317354240 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_1 : certified 25806425799 24271429824 [29, 43] := branch (takeCase row_6_1_2_1_1 (takeCase row_6_1_2_1_2 (takeCase row_6_1_2_1_3 (capEnd (by decide)))))

private lemma row_6_1_2_2_1 : certified 17212886007933 16777625865840 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 609 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2_2 : certified 499173694230057 487110404304888 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 593547793377 559254195528 [29, 43] := branch (takeCase row_6_1_2_2_1 (takeCase row_6_1_2_2_2 (capEnd (by decide))))

private lemma row_6_1_2_3_1 : certified 395896378182459 385915734201600 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_3_2 : certified 11480994967291311 11204420149653120 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_3 : certified 13651599247671 12863857806720 [29, 43] := branch (takeCase row_6_1_2_3_1 (takeCase row_6_1_2_3_2 (capEnd (by decide))))

private lemma row_6_1_2_4_1 : certified 9105616698196557 8876092225924080 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_4 : certified 313986782696433 295869740864136 [29, 43] := branch (takeCase row_6_1_2_4_1 (capEnd (by decide)))

private lemma row_6_1_2 : certified 1122018513 1011309576 [23, 29, 43] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase row_6_1_2_3 (takeCase row_6_1_2_4 (capEnd (by decide))))))

private lemma row_6_1_3_1_1 : certified 12722567918907 12380801011200 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_6_1_3_1_2 : certified 368954469648303 359455922691840 [43] := branch (takeCase (fun _ => quick 27753 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_1_3 : certified 10699679619800787 10424634451430400 [43] := branch (takeCase (fun _ => quick 27753 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_1 : certified 438709238583 412693367040 [29, 43] := branch (takeCase row_6_1_3_1_1 (takeCase row_6_1_3_1_2 (takeCase row_6_1_3_1_3 (capEnd (by decide)))))

private lemma row_6_1_3_2_1 : certified 292619062134861 285274289966400 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_2_2 : certified 8485952801910969 8282463552024480 [43] := branch (takeCase (fun _ => quick 194271 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_2 : certified 10090312487409 9509142998880 [29, 43] := branch (takeCase row_6_1_3_2_1 (takeCase row_6_1_3_2_2 (capEnd (by decide))))

private lemma row_6_1_3_3_1 : certified 6730238429101803 6561824535936000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_3 : certified 232077187210407 218727484531200 [29, 43] := branch (takeCase row_6_1_3_3_1 (capEnd (by decide)))

private lemma row_6_1_3 : certified 19074314721 17195556960 [23, 29, 43] := branch (takeCase row_6_1_3_1 (takeCase row_6_1_3_2 (takeCase row_6_1_3_3 (capEnd (by decide)))))

private lemma row_6_1_4_1_1 : certified 216283654621419 210475988991360 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_6_1_4_1_2 : certified 6272225984021151 6110819547049152 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_6_1_4_1 : certified 7458057055911 7015866299712 [29, 43] := branch (takeCase row_6_1_4_1_1 (takeCase row_6_1_4_1_2 (capEnd (by decide))))

private lemma row_6_1_4_2_1 : certified 4974524056292637 4849717579675920 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_6_1_4_2 : certified 171535312285953 161657252655864 [29, 43] := branch (takeCase row_6_1_4_2_1 (capEnd (by decide)))

private lemma row_6_1_4 : certified 324263350257 292327762488 [23, 29, 43] := branch (takeCase row_6_1_4_1 (takeCase row_6_1_4_2 (capEnd (by decide))))

private lemma row_6_1_5_1_1 : certified 3676822128564123 3578094184654080 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_6_1_5_1 : certified 126786969950487 119269806155136 [29, 43] := branch (takeCase row_6_1_5_1_1 (capEnd (by decide)))

private lemma row_6_1_5 : certified 5512476954369 4969575256464 [23, 29, 43] := branch (takeCase row_6_1_5_1 (capEnd (by decide)))

private lemma row_6_1 : certified 3882417 3294168 [17, 23, 29, 43] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1_1 : certified 484249989993 473174291520 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_6_2_1_1_2 : certified 14043249709797 13737826930464 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_1_3 : certified 407254241584113 398412753459840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 16698275517 15772476384 [29, 43] := branch (takeCase row_6_2_1_1_1 (takeCase row_6_2_1_1_2 (takeCase row_6_2_1_1_3 (capEnd (by decide)))))

private lemma row_6_2_1_2_1 : certified 11137749769839 10902724300440 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2_2 : certified 322994743325331 316542428856108 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_2_3 : certified 9366847556434599 9180093860970480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 384060336891 363424143348 [29, 43] := branch (takeCase row_6_2_1_2_1 (takeCase row_6_2_1_2_2 (takeCase row_6_2_1_2_3 (capEnd (by decide)))))

private lemma row_6_2_1_3_1 : certified 256168244706297 250782374505600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_3_2 : certified 7428879096482613 7281048273145920 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_3 : certified 8833387748493 8359412483520 [29, 43] := branch (takeCase row_6_2_1_3_1 (takeCase row_6_2_1_3_2 (capEnd (by decide))))

private lemma row_6_2_1_4_1 : certified 5891869628244831 5768014329224280 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_4 : certified 203167918215339 192267144307476 [29, 43] := branch (takeCase row_6_2_1_4_1 (capEnd (by decide)))

private lemma row_6_2_1 : certified 726011979 657186516 [23, 29, 43] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase row_6_2_1_3 (takeCase row_6_2_1_4 (capEnd (by decide))))))

private lemma row_6_2_2_1_1 : certified 8232249829881 8070250416480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_2_1_2 : certified 238735245066549 234306270425136 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_2_1_3 : certified 6923322106929921 6795150850676160 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_1 : certified 283870683789 269008347216 [29, 43] := branch (takeCase row_6_2_2_1_1 (takeCase row_6_2_2_1_2 (takeCase row_6_2_2_1_3 (capEnd (by decide)))))

private lemma row_6_2_2_2_1 : certified 189341746087263 185952020013060 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_2_2_2 : certified 5490910636530627 5398806981045842 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_2 : certified 6529025727147 6198400667102 [29, 43] := branch (takeCase row_6_2_2_2_1 (takeCase row_6_2_2_2_2 (capEnd (by decide))))

private lemma row_6_2_2_3_1 : certified 4354860160007049 4277232720734400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_3 : certified 150167591724381 142574424024480 [29, 43] := branch (takeCase row_6_2_2_3_1 (capEnd (by decide)))

private lemma row_6_2_2 : certified 12342203643 11208681134 [23, 29, 43] := branch (takeCase row_6_2_2_1 (takeCase row_6_2_2_2 (takeCase row_6_2_2_3 (capEnd (by decide)))))

private lemma row_6_2_3_1_1 : certified 139948247107977 137220544540800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_3_1_2 : certified 4058499166131333 3983969809834560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_3_1 : certified 4825801624413 4574018151360 [29, 43] := branch (takeCase row_6_2_3_1_1 (takeCase row_6_2_3_1_2 (capEnd (by decide))))

private lemma row_6_2_3_2_1 : certified 3218809683483471 3161790047127600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_3_2 : certified 110993437361499 105393001570920 [29, 43] := branch (takeCase row_6_2_3_2_1 (capEnd (by decide)))

private lemma row_6_2_3 : certified 209817461931 190584089640 [23, 29, 43] := branch (takeCase row_6_2_3_1 (takeCase row_6_2_3_2 (capEnd (by decide))))

private lemma row_6_2_4_1_1 : certified 2379120200835609 2332775544654240 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_4_1 : certified 82038627615021 77759184821808 [29, 43] := branch (takeCase row_6_2_4_1_1 (capEnd (by decide)))

private lemma row_6_2_4 : certified 3566896852827 3239966034242 [23, 29, 43] := branch (takeCase row_6_2_4_1 (capEnd (by decide)))

private lemma row_6_2 : certified 42706587 36510362 [17, 23, 29, 43] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1_1 : certified 5326749889923 5208474908160 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_6_3_1_1_2 : certified 154475746807767 151219388166912 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_3_1_1_3 : certified 4479796657425243 4385535872670720 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_1 : certified 183681030687 173615830272 [29, 43] := branch (takeCase row_6_3_1_1_1 (takeCase row_6_3_1_1_2 (takeCase row_6_3_1_1_3 (capEnd (by decide)))))

private lemma row_6_3_1_2_1 : certified 122515247468229 120011942675520 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_3_1_2_2 : certified 3552942176578641 3484346735679264 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_2 : certified 4224663705801 4000398089184 [29, 43] := branch (takeCase row_6_3_1_2_1 (takeCase row_6_3_1_2_2 (capEnd (by decide))))

private lemma row_6_3_1_3_1 : certified 2817850691769267 2760491701324800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_3 : certified 97167265233423 92016390044160 [29, 43] := branch (takeCase row_6_3_1_3_1 (capEnd (by decide)))

private lemma row_6_3_1 : certified 7986131769 7233992928 [23, 29, 43] := branch (takeCase row_6_3_1_1 (takeCase row_6_3_1_2 (takeCase row_6_3_1_3 (capEnd (by decide)))))

private lemma row_6_3_2_1_1 : certified 90554748128691 88833433155840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_3_2_1_2 : certified 2626087695732039 2579130675957888 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_2_1 : certified 3122577521679 2961114438528 [29, 43] := branch (takeCase row_6_3_2_1_1 (takeCase row_6_3_2_1_2 (capEnd (by decide))))

private lemma row_6_3_2_2_1 : certified 2082759206959893 2046870355632480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_2_2 : certified 71819282998617 68229011854416 [29, 43] := branch (takeCase row_6_3_2_2_1 (capEnd (by decide)))

private lemma row_6_3_2 : certified 135764240073 123379768272 [23, 29, 43] := branch (takeCase row_6_3_2_1 (takeCase row_6_3_2_2 (capEnd (by decide))))

private lemma row_6_3_3_1_1 : certified 1539430718187747 1510457723366400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_3_1 : certified 53083817868543 50348590778880 [29, 43] := branch (takeCase row_6_3_3_1_1 (capEnd (by decide)))

private lemma row_6_3_3 : certified 2307992081241 2097857949120 [23, 29, 43] := branch (takeCase row_6_3_3_1 (capEnd (by decide)))

private lemma row_6_3 : certified 469772457 401888496 [17, 23, 29, 43] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1_1_1 : certified 58594248789153 57296781691200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_4_1_1_2 : certified 1699233214885437 1663516561767840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_1_1 : certified 2020491337557 1909892723040 [29, 43] := branch (takeCase row_6_4_1_1_1 (takeCase row_6_4_1_1_2 (capEnd (by decide))))

private lemma row_6_4_1_2_1 : certified 1347667722150519 1320213344801400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_1_2 : certified 46471300763811 44007111493380 [29, 43] := branch (takeCase row_6_4_1_2_1 (capEnd (by decide)))

private lemma row_6_4_1 : certified 87847449459 79578863460 [23, 29, 43] := branch (takeCase row_6_4_1_1 (takeCase row_6_4_1_2 (capEnd (by decide))))

private lemma row_6_4_2_1_1 : certified 996102229415601 977228443288800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_2_1 : certified 34348352738469 32574281442960 [29, 43] := branch (takeCase row_6_4_2_1_1 (capEnd (by decide)))

private lemma row_6_4_2 : certified 1493406640803 1357261726790 [23, 29, 43] := branch (takeCase row_6_4_2_1 (capEnd (by decide)))

private lemma row_6_4 : certified 5167497027 4421047970 [17, 23, 29, 43] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (capEnd (by decide))))

private lemma row_6_5_1_1_1 : certified 644536736680683 630268156304640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_5_1_1 : certified 22225404713127 21008938543488 [29, 43] := branch (takeCase row_6_5_1_1_1 (capEnd (by decide)))

private lemma row_6_5_1 : certified 966321944049 875372439312 [23, 29, 43] := branch (takeCase row_6_5_1_1 (capEnd (by decide)))

private lemma row_6_5_2_1_1 : certified 10957124523571611 10749573554751360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_5_2_1 : certified 377831880123159 358319118491712 [29, 43] := branch (takeCase row_6_5_2_1_1 (capEnd (by decide)))

private lemma row_6_5_2 : certified 16427473048833 14929963270488 [23, 29, 43] := branch (takeCase row_6_5_2_1 (capEnd (by decide)))

private lemma row_6_5 : certified 56842467297 48631802184 [17, 23, 29, 43] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1_1_1 : certified 7089904103487513 6932953277052480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_6_1_1 : certified 244479451844397 231098442568416 [29, 43] := branch (takeCase row_6_6_1_1_1 (capEnd (by decide)))

private lemma row_6_6_1 : certified 10629541384539 9629101773684 [23, 29, 43] := branch (takeCase row_6_6_1_1 (capEnd (by decide)))

private lemma row_6_6 : certified 625267140267 534950098538 [17, 23, 29, 43] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6 : certified 352947 274514 [11, 17, 23, 29, 43] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (capEnd (by decide))))))))

private lemma row_7_1_1_1_1 : certified 308159084541 298847232000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 49420391915767 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_7_1_1_1_2 : certified 8936613451689 8676531302400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 3470139553145123 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_1_3 : certified 259161790098981 251629369344000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 153145677386842687 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_1_4 : certified 7515691912870449 7297261672550400 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_1 : certified 10626175329 9961574400 [29, 43] := branch (takeCase row_7_1_1_1_1 (takeCase row_7_1_1_1_2 (takeCase row_7_1_1_1_3 (takeCase row_7_1_1_1_4 (capEnd (by decide))))))

private lemma row_7_1_1_2_1 : certified 7087658944443 6885938304000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2_2 : certified 205542109388847 199921742092800 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2_3 : certified 5960721172276563 5797960051968000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_2 : certified 244402032567 229531276800 [29, 43] := branch (takeCase row_7_1_1_2_1 (takeCase row_7_1_1_2_2 (takeCase row_7_1_1_2_3 (capEnd (by decide)))))

private lemma row_7_1_1_3_1 : certified 163016155722189 158389032960000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 23185611890764423 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_3_2 : certified 4727468515943481 4598561590272000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_3 : certified 5621246749041 5279634432000 [29, 43] := branch (takeCase row_7_1_1_3_1 (takeCase row_7_1_1_3_2 (capEnd (by decide))))

private lemma row_7_1_1_4_1 : certified 3749371581610347 3642960210048000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_4 : certified 129288675227943 121432007001600 [29, 43] := branch (takeCase row_7_1_1_4_1 (capEnd (by decide)))

private lemma row_7_1_1 : certified 462007623 415065600 [23, 29, 43] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase row_7_1_1_3 (takeCase row_7_1_1_4 (capEnd (by decide))))))

private lemma row_7_1_2_1_1 : certified 5238704437197 5097005568000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 2682979801327751 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_7_1_2_1_2 : certified 151922428678713 147983061657600 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 65455525840927219 (by decide)) (capEnd (by decide))))

private lemma row_7_1_2_1_3 : certified 4405750431682677 4291678688256000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_1 : certified 180644980593 169900185600 [29, 43] := branch (takeCase row_7_1_2_1_1 (takeCase row_7_1_2_1_2 (takeCase row_7_1_2_1_3 (capEnd (by decide)))))

private lemma row_7_1_2_2_1 : certified 120490202055531 117443503296000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_7_1_2_2_2 : certified 3494215859610399 3409776379027200 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_2 : certified 4154834553639 3914783443200 [29, 43] := branch (takeCase row_7_1_2_2_1 (takeCase row_7_1_2_2_2 (capEnd (by decide))))

private lemma row_7_1_2_3_1 : certified 2771274647277213 2701412951040000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_3 : certified 95561194733697 90047098368000 [29, 43] := branch (takeCase row_7_1_2_3_1 (capEnd (by decide)))

private lemma row_7_1_2 : certified 7854129591 7079174400 [23, 29, 43] := branch (takeCase row_7_1_2_1 (takeCase row_7_1_2_2 (takeCase row_7_1_2_3 (capEnd (by decide)))))

private lemma row_7_1_3_1_1 : certified 89057975432349 86665697280000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (takeCase (fun _ => quick 87 (by decide)) (capEnd (by decide))))

private lemma row_7_1_3_1_2 : certified 2582681287538121 2516194077696000 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_7_1_3_1 : certified 3070964670081 2888856576000 [29, 43] := branch (takeCase row_7_1_3_1_1 (takeCase row_7_1_3_1_2 (capEnd (by decide))))

private lemma row_7_1_3_2_1 : certified 2048333434944027 1996922108160000 [43] := branch (takeCase (fun _ => quick 6699 (by decide)) (capEnd (by decide)))

private lemma row_7_1_3_2 : certified 70632187411863 66564070272000 [29, 43] := branch (takeCase row_7_1_3_2_1 (capEnd (by decide)))

private lemma row_7_1_3 : certified 133520203047 120369024000 [23, 29, 43] := branch (takeCase row_7_1_3_1 (takeCase row_7_1_3_2 (capEnd (by decide))))

private lemma row_7_1_4_1_1 : certified 1513985582349933 1473333456384000 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_7_1_4_1 : certified 52206399391377 49111115212800 [29, 43] := branch (takeCase row_7_1_4_1_1 (capEnd (by decide)))

private lemma row_7_1_4 : certified 2269843451799 2046296467200 [23, 29, 43] := branch (takeCase row_7_1_4_1 (capEnd (by decide)))

private lemma row_7_1 : certified 27176919 23059200 [17, 23, 29, 43] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1_1 : certified 3389749929951 3312223488000 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_7_2_1_1_2 : certified 98302747968579 96164888601600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_2_1_1_3 : certified 2850779691088791 2788892176896000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_1 : certified 116887928619 110407449600 [29, 43] := branch (takeCase row_7_2_1_1_1 (takeCase row_7_2_1_1_2 (takeCase row_7_2_1_1_3 (capEnd (by decide)))))

private lemma row_7_2_1_2_1 : certified 77964248388873 76319149536000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_2_1_2_2 : certified 2260963203277317 2215799308195200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_2 : certified 2688422358237 2543971651200 [29, 43] := branch (takeCase row_7_2_1_2_1 (takeCase row_7_2_1_2_2 (capEnd (by decide))))

private lemma row_7_2_1_3_1 : certified 1793177712944079 1755478448640000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_3 : certified 61833714239451 58515948288000 [29, 43] := branch (takeCase row_7_2_1_3_1 (capEnd (by decide)))

private lemma row_7_2_1 : certified 5082083853 4600310400 [23, 29, 43] := branch (takeCase row_7_2_1_1 (takeCase row_7_2_1_2 (takeCase row_7_2_1_3 (capEnd (by decide)))))

private lemma row_7_2_2_1_1 : certified 57625748809167 56491811712000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_2_2_1_2 : certified 1671146715465843 1640145600038400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2_1 : certified 1987094786523 1883060390400 [29, 43] := branch (takeCase row_7_2_2_1_1 (takeCase row_7_2_2_1_2 (capEnd (by decide))))

private lemma row_7_2_2_2_1 : certified 1325392222610841 1301665494864000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2_2 : certified 45703180090029 43388849828800 [29, 43] := branch (takeCase row_7_2_2_2_1 (capEnd (by decide)))

private lemma row_7_2_2 : certified 86395425501 78460849600 [23, 29, 43] := branch (takeCase row_7_2_2_1 (takeCase row_7_2_2_2 (capEnd (by decide))))

private lemma row_7_2_3_1_1 : certified 979637729755839 960544811520000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_3_1 : certified 33780611370891 32018160384000 [29, 43] := branch (takeCase row_7_2_3_1_1 (capEnd (by decide)))

private lemma row_7_2_3 : certified 1468722233517 1334090016000 [23, 29, 43] := branch (takeCase row_7_2_3_1 (capEnd (by decide)))

private lemma row_7_2 : certified 298946109 255572800 [17, 23, 29, 43] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (capEnd (by decide)))))

private lemma row_7_3_1_1_1 : certified 37287249229461 36459362304000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_3_1_1_2 : certified 1081330227654369 1058536818892800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1_1 : certified 1285767214809 1215312076800 [29, 43] := branch (takeCase row_7_3_1_1_1 (takeCase row_7_3_1_1_2 (capEnd (by decide))))

private lemma row_7_3_1_2_1 : certified 857606732277603 840084473088000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1_2 : certified 29572645940607 28002815769600 [29, 43] := branch (takeCase row_7_3_1_2_1 (capEnd (by decide)))

private lemma row_7_3_1 : certified 55902922383 50638003200 [23, 29, 43] := branch (takeCase row_7_3_1_1 (takeCase row_7_3_1_2 (capEnd (by decide))))

private lemma row_7_3_2_1_1 : certified 633883236900837 621834679296000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_2_1 : certified 21858042651753 20727822643200 [29, 43] := branch (takeCase row_7_3_2_1_1 (capEnd (by decide)))

private lemma row_7_3_2 : certified 950349680511 863659276800 [23, 29, 43] := branch (takeCase row_7_3_2_1 (capEnd (by decide)))

private lemma row_7_3_3_1_1 : certified 10776015027314229 10573215068160000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_3_1 : certified 371586725079801 352440502272000 [29, 43] := branch (takeCase row_7_3_3_1_1 (capEnd (by decide)))

private lemma row_7_3_3 : certified 16155944568687 14685020928000 [23, 29, 43] := branch (takeCase row_7_3_3_1 (capEnd (by decide)))

private lemma row_7_3 : certified 3288407199 2813222400 [17, 23, 29, 43] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1_1_1 : certified 410159741524071 401077889280000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_4_1_1 : certified 14143439362899 13369262976000 [29, 43] := branch (takeCase row_7_4_1_1_1 (capEnd (by decide)))

private lemma row_7_4_1_2_1 : certified 9433674055053633 9241503032160000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_4_1_2 : certified 325299105346677 308050101072000 [29, 43] := branch (takeCase row_7_4_1_2_1 (capEnd (by decide)))

private lemma row_7_4_1 : certified 614932146213 557052624000 [23, 29, 43] := branch (takeCase row_7_4_1_1 (takeCase row_7_4_1_2 (capEnd (by decide))))

private lemma row_7_4_2_1_1 : certified 6972715605909207 6840606222720000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_4_2_1 : certified 240438469169283 228020207424000 [29, 43] := branch (takeCase row_7_4_2_1_1 (capEnd (by decide)))

private lemma row_7_4_2 : certified 10453846485621 9500841976000 [23, 29, 43] := branch (takeCase row_7_4_2_1 (capEnd (by decide)))

private lemma row_7_4 : certified 36172479189 30947368000 [17, 23, 29, 43] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1_1_1 : certified 4511757156764781 4411881686016000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_5_1_1 : certified 155577832991889 147062722867200 [29, 43] := branch (takeCase row_7_5_1_1_1 (capEnd (by decide)))

private lemma row_7_5_1 : certified 6764253608343 6127613452800 [23, 29, 43] := branch (takeCase row_7_5_1_1 (capEnd (by decide)))

private lemma row_7_5 : certified 397897271079 340422969600 [17, 23, 29, 43] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7 : certified 2470629 1921600 [11, 17, 23, 29, 43] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (capEnd (by decide)))))))

private lemma row_8_1_1_1_1 : certified 2157113591787 2091930935040 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1041353925156241 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))))

private lemma row_8_1_1_1_2 : certified 62556294161823 60735728147328 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 9259277934479237 (by decide)) (capEnd (by decide))))

private lemma row_8_1_1_1_3 : certified 1814132530692867 1761405847303680 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_1 : certified 74383227303 69731031168 [29, 43] := branch (takeCase row_8_1_1_1_1 (takeCase row_8_1_1_1_2 (takeCase row_8_1_1_1_3 (capEnd (by decide)))))

private lemma row_8_1_1_2_1 : certified 49613612611101 48201575294880 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_8_1_1_2_2 : certified 1438794765721929 1399452402728016 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_2 : certified 1710814227969 1606719176496 [29, 43] := branch (takeCase row_8_1_1_2_1 (takeCase row_8_1_1_2_2 (capEnd (by decide))))

private lemma row_8_1_1_3_1 : certified 1141113090055323 1108723395571200 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_3 : certified 39348727243287 36957446519040 [29, 43] := branch (takeCase row_8_1_1_3_1 (capEnd (by decide)))

private lemma row_8_1_1 : certified 3234053361 2905459632 [23, 29, 43] := branch (takeCase row_8_1_1_1 (takeCase row_8_1_1_2 (takeCase row_8_1_1_3 (capEnd (by decide)))))

private lemma row_8_1_2_1_1 : certified 36670931060379 35679044280960 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 19140985661300993 (by decide)) (capEnd (by decide))))

private lemma row_8_1_2_1_2 : certified 1063457000750991 1035881585623872 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2_1 : certified 1264514864151 1189301476032 [29, 43] := branch (takeCase row_8_1_2_1_1 (takeCase row_8_1_2_1_2 (capEnd (by decide))))

private lemma row_8_1_2_2_1 : certified 843431414388717 822104645307120 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2_2 : certified 29083841875473 27403488176904 [29, 43] := branch (takeCase row_8_1_2_2_1 (capEnd (by decide)))

private lemma row_8_1_2 : certified 54978907137 49554228168 [23, 29, 43] := branch (takeCase row_8_1_2_1 (takeCase row_8_1_2_2 (capEnd (by decide))))

private lemma row_8_1_3_1_1 : certified 623405828026443 606659971161600 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_8_1_3_1 : certified 21496752690567 20221999038720 [29, 43] := branch (takeCase row_8_1_3_1_1 (capEnd (by decide)))

private lemma row_8_1_3 : certified 934641421329 842583293280 [23, 29, 43] := branch (takeCase row_8_1_3_1 (capEnd (by decide)))

private lemma row_8_1_4_1_1 : certified 10597899076449531 10313335728132480 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_8_1_4_1 : certified 365444795739639 343777857604416 [29, 43] := branch (takeCase row_8_1_4_1_1 (capEnd (by decide)))

private lemma row_8_1_4 : certified 15888904162593 14324077400184 [23, 29, 43] := branch (takeCase row_8_1_4_1 (capEnd (by decide)))

private lemma row_8_1 : certified 190238433 161414424 [17, 23, 29, 43] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1_1 : certified 23728249509657 23185567863360 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_8_2_1_1_2 : certified 688119235780053 673154320299552 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_1 : certified 818215500333 772852262112 [29, 43] := branch (takeCase row_8_2_1_1_1 (takeCase row_8_2_1_1_2 (capEnd (by decide))))

private lemma row_8_2_1_2_1 : certified 545749738722111 534234126184920 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_2 : certified 18818956507659 17807804206164 [29, 43] := branch (takeCase row_8_2_1_2_1 (capEnd (by decide)))

private lemma row_8_2_1 : certified 35574586971 32202177588 [23, 29, 43] := branch (takeCase row_8_2_1_1 (takeCase row_8_2_1_2 (capEnd (by decide))))

private lemma row_8_2_2_1_1 : certified 403380241664169 395442740780640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_2_1 : certified 13909663505661 13181424692688 [29, 43] := branch (takeCase row_8_2_2_1_1 (capEnd (by decide)))

private lemma row_8_2_2_2_1 : certified 9277745558275887 9111659818820580 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_2_2 : certified 319922260630203 303721993960686 [29, 43] := branch (takeCase row_8_2_2_2_1 (capEnd (by decide)))

private lemma row_8_2_2 : certified 604767978507 549226028862 [23, 29, 43] := branch (takeCase row_8_2_2_1 (takeCase row_8_2_2_2 (capEnd (by decide))))

private lemma row_8_2_3_1_1 : certified 6857464108290873 6723814680374400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_3_1 : certified 236464279596237 224127156012480 [29, 43] := branch (takeCase row_8_2_3_1_1 (capEnd (by decide)))

private lemma row_8_2_3 : certified 10281055634619 9338631500520 [23, 29, 43] := branch (takeCase row_8_2_3_1 (capEnd (by decide)))

private lemma row_8_2 : certified 2092622763 1789009866 [17, 23, 29, 43] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1_1_1 : certified 261010744606227 255215574074880 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_8_3_1_1_2 : certified 7569311593580583 7409758833974016 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_3_1_1 : certified 9000370503663 8507185802496 [29, 43] := branch (takeCase row_8_3_1_1_1 (takeCase row_8_3_1_1_2 (capEnd (by decide))))

private lemma row_8_3_1_2_1 : certified 6003247125943221 5880592185975360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_3_1_2 : certified 207008521584249 196019739532512 [29, 43] := branch (takeCase row_8_3_1_2_1 (capEnd (by decide)))

private lemma row_8_3_1 : certified 391320456681 354466075104 [23, 29, 43] := branch (takeCase row_8_3_1_1 (takeCase row_8_3_1_2 (capEnd (by decide))))

private lemma row_8_3_2_1_1 : certified 4437182658305859 4352843402277120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_3_2_1 : certified 153006298562271 145094780075904 [29, 43] := branch (takeCase row_8_3_2_1_1 (capEnd (by decide)))

private lemma row_8_3_2 : certified 6652447763577 6045615836496 [23, 29, 43] := branch (takeCase row_8_3_2_1 (capEnd (by decide)))

private lemma row_8_3 : certified 23018850393 19692559728 [17, 23, 29, 43] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1_1_1 : certified 2871118190668497 2807545642401600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_4_1_1 : certified 99004075540293 93584854746720 [29, 43] := branch (takeCase row_8_4_1_1_1 (capEnd (by decide)))

private lemma row_8_4_1 : certified 4304525023491 3899368947780 [23, 29, 43] := branch (takeCase row_8_4_1_1 (capEnd (by decide)))

private lemma row_8_4 : certified 253207354323 216631608210 [17, 23, 29, 43] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8 : certified 17294403 13451202 [11, 17, 23, 29, 43] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (capEnd (by decide))))))

private lemma row_9_1_1_1_1 : certified 15099795142509 14643516856320 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_9_1_1_1_2 : certified 437894059132761 425150106061824 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_1 : certified 520682591121 488117228544 [29, 43] := branch (takeCase row_9_1_1_1_1 (takeCase row_9_1_1_1_2 (capEnd (by decide))))

private lemma row_9_1_1_2_1 : certified 347295288277707 337411034231040 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_2_2 : certified 10071563360053503 9796167027174528 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_2 : certified 11975699595783 11247034474368 [29, 43] := branch (takeCase row_9_1_1_2_1 (takeCase row_9_1_1_2_2 (capEnd (by decide))))

private lemma row_9_1_1_3_1 : certified 7987791630387261 7761063933849600 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_3 : certified 275441090703009 258702131128320 [29, 43] := branch (takeCase row_9_1_1_3_1 (capEnd (by decide)))

private lemma row_9_1_1 : certified 22638373527 20338217856 [23, 29, 43] := branch (takeCase row_9_1_1_1 (takeCase row_9_1_1_2 (takeCase row_9_1_1_3 (capEnd (by decide)))))

private lemma row_9_1_2_1_1 : certified 256696517422653 249753315271680 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_9_1_2_1_2 : certified 7444199005256937 7251171253387776 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_9_1_2_1 : certified 8851604049057 8325110509056 [29, 43] := branch (takeCase row_9_1_2_1_1 (takeCase row_9_1_2_1_2 (capEnd (by decide))))

private lemma row_9_1_2_2_1 : certified 5904019900721019 5754732639384960 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_1_2_2 : certified 203586893128311 191824421312832 [29, 43] := branch (takeCase row_9_1_2_2_1 (capEnd (by decide)))

private lemma row_9_1_2 : certified 384852349959 346879604544 [23, 29, 43] := branch (takeCase row_9_1_2_1 (takeCase row_9_1_2_2 (capEnd (by decide))))

private lemma row_9_1_3_1_1 : certified 4363840796185101 4246619888332800 [43] := branch (takeCase (fun _ => quick 957 (by decide)) (capEnd (by decide)))

private lemma row_9_1_3_1 : certified 150477268833969 141553996277760 [29, 43] := branch (takeCase row_9_1_3_1_1 (capEnd (by decide)))

private lemma row_9_1_3 : certified 6542489949303 5898083178240 [23, 29, 43] := branch (takeCase row_9_1_3_1 (capEnd (by decide)))

private lemma row_9_1 : certified 1331669031 1129900992 [17, 23, 29, 43] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1_1_1 : certified 166097746567599 162298978490880 [43] := branch (takeCase (fun _ => quick 2541 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_9_2_1_1_2 : certified 4816834650460371 4712080342185216 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_2_1_1 : certified 5727508502331 5409965949696 [29, 43] := branch (takeCase row_9_2_1_1_1 (takeCase row_9_2_1_1_2 (capEnd (by decide))))

private lemma row_9_2_1_2_1 : certified 3820248171054777 3739638962727360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_2_1_2 : certified 131732695553613 124654632090912 [29, 43] := branch (takeCase row_9_2_1_2_1 (capEnd (by decide)))

private lemma row_9_2_1 : certified 249022108797 225415247904 [23, 29, 43] := branch (takeCase row_9_2_1_1 (takeCase row_9_2_1_2 (capEnd (by decide))))

private lemma row_9_2_2_1_1 : certified 2823661691649183 2768099244261120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_2_2_1 : certified 97367644539627 92269974808704 [29, 43] := branch (takeCase row_9_2_2_1_1 (capEnd (by decide)))

private lemma row_9_2_2 : certified 4233375849549 3844582283696 [23, 29, 43] := branch (takeCase row_9_2_2_1 (capEnd (by decide)))

private lemma row_9_2 : certified 14648359341 12523069328 [17, 23, 29, 43] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1_1_1 : certified 1827075212243589 1786509056471040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_3_1_1 : certified 63002593525641 59550301882368 [29, 43] := branch (takeCase row_9_3_1_1_1 (capEnd (by decide)))

private lemma row_9_3_1 : certified 2739243196767 2481262578432 [23, 29, 43] := branch (takeCase row_9_3_1_1 (capEnd (by decide)))

private lemma row_9_3 : certified 161131952751 137847921024 [17, 23, 29, 43] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9 : certified 121060821 94158416 [11, 17, 23, 29, 43] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (capEnd (by decide)))))

private lemma row_10_1_1_1_1 : certified 105698565997563 102504618305280 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 34531882062439009 (by decide)) (capEnd (by decide))))

private lemma row_10_1_1_1_2 : certified 3065258413929327 2976050751463296 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_10_1_1_1 : certified 3644778137847 3416820610176 [29, 43] := branch (takeCase row_10_1_1_1_1 (takeCase row_10_1_1_1_2 (capEnd (by decide))))

private lemma row_10_1_1_2_1 : certified 2431067017943949 2361877246784160 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_10_1_1_2 : certified 83829897170481 78729241559472 [29, 43] := branch (takeCase row_10_1_1_2_1 (capEnd (by decide)))

private lemma row_10_1_1 : certified 158468614689 142367525424 [23, 29, 43] := branch (takeCase row_10_1_1_1 (takeCase row_10_1_1_2 (capEnd (by decide))))

private lemma row_10_1_2_1_1 : certified 1796875621958571 1748273212206720 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_10_1_2_1 : certified 61961228343399 58275773740224 [29, 43] := branch (takeCase row_10_1_2_1_1 (capEnd (by decide)))

private lemma row_10_1_2 : certified 2693966449713 2428157239176 [23, 29, 43] := branch (takeCase row_10_1_2_1 (capEnd (by decide)))

private lemma row_10_1 : certified 9321683217 7909306968 [17, 23, 29, 43] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1_1_1 : certified 1162684225973193 1136092852883520 [43] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_10_2_1_1 : certified 40092559516317 37869761762784 [29, 43] := branch (takeCase row_10_2_1_1_1 (capEnd (by decide)))

private lemma row_10_2_1 : certified 1743154761579 1577906740116 [23, 29, 43] := branch (takeCase row_10_2_1_1 (capEnd (by decide)))

private lemma row_10_2 : certified 102538515387 87661485562 [17, 23, 29, 43] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10 : certified 847425747 659108914 [11, 17, 23, 29, 43] := branch (takeCase row_10_1 (takeCase row_10_2 (capEnd (by decide))))

private lemma row_11_1_1_1_1 : certified 739889961982941 717532328448000 [43] := branch (takeCase (fun _ => quick 1419 (by decide)) (capEnd (by decide)))

private lemma row_11_1_1_1 : certified 25513446964929 23917744281600 [29, 43] := branch (takeCase row_11_1_1_1_1 (capEnd (by decide)))

private lemma row_11_1_1 : certified 1109280302823 996572678400 [23, 29, 43] := branch (takeCase row_11_1_1_1 (capEnd (by decide)))

private lemma row_11_1 : certified 65251782519 55365148800 [17, 23, 29, 43] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1_1_1 : certified 8138789581812351 7952649973632000 [43] := branch (takeCase (fun _ => quick 9933 (by decide)) (capEnd (by decide)))

private lemma row_11_2_1_1 : certified 280647916614219 265088332454400 [29, 43] := branch (takeCase row_11_2_1_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 12202083331053 11045347185600 [23, 29, 43] := branch (takeCase row_11_2_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 717769607709 613630399200 [17, 23, 29, 43] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11 : certified 5931980229 4613762400 [11, 17, 23, 29, 43] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1_1_1_1 : certified 5179229733880587 5022726299447040 [43] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_12_1_1_1 : certified 178594128754503 167424209981568 [29, 43] := branch (takeCase row_12_1_1_1_1 (capEnd (by decide)))

private lemma row_12_1_1 : certified 7764962119761 6976008749232 [23, 29, 43] := branch (takeCase row_12_1_1_1 (capEnd (by decide)))

private lemma row_12_1 : certified 456762477633 387556041624 [17, 23, 29, 43] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12 : certified 41523861603 32296336802 [11, 17, 23, 29, 43] := branch (takeCase row_12_1 (capEnd (by decide)))

private lemma row : certified 3 2 [7, 11, 17, 23, 29, 43] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (capEnd (by decide))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 7, 11, 17, 21, 23, 29, 33, 43, 51, 69, 77, 87, 119, 129, 161, 187, 203, 231, 253, 301, 319, 357, 391, 473, 483, 493, 561, 609, 667, 731, 759, 903, 957, 989, 1173, 1247, 1309, 1419, 1479, 1771, 2001, 2193, 2233, 2737, 2967, 3311, 3451, 3741, 3927, 4301, 4669, 5117, 5313, 5423, 6699, 6923, 7337, 8041, 8211, 8729, 9933, 10353, 10879, 11339, 12903, 13717, 14007, 15351, 16269, 16813, 20769, 21199, 22011, 24123, 26187, 28681, 30107, 32637, 34017, 37961, 41151, 50439, 51359, 56287, 63597, 76153, 79373, 86043, 90321, 96019, 113883, 117691, 124729, 148393, 154077, 168861, 184943, 200767, 228459, 233189, 238119, 288057, 315491, 353073, 374187, 445179, 487577, 554829, 602301, 699567, 873103, 946473, 1294601, 1462731, 1632323, 2208437, 2619309, 3413039, 3883803, 4896969, 5363347, 6625311, 10239117, 16090041, 37543429]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 112630287 21 17 106341873 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (lo : E < 17)
    (he : 2*A*3+E = sig (A*3)) (ho : Odd A) (mult : 4 ∣ sig (A*3))
    (ne : sig (A*3) ≠ 2*(A*3)+6) (tiny : sig (A*3) ≠ 2*(A*3)+2) : E=10 ∨ E=14 := by
  obtain ⟨v,hv⟩ := ho
  omega

set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 45 ≤ p) (hq : p+2 ≤ q)
    (c d e f g h a b : ℕ) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 3*7^c*11^d*17^e*23^f*29^g*43^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 3*7^c*11^d*17^e*23^f*29^g*43^h
  let D := 2*geomSum 7 c*geomSum 11 d*geomSum 17 e*geomSum 23 f*geomSum 29 g*geomSum 43 h
  let m := p^a*q^b
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 112630287 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow hc.ne' 7)) (Nat.le_self_pow hd.ne' 11))
      (Nat.le_self_pow he.ne' 17)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 29)) (Nat.le_self_pow hh.ne' 43))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 45^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 45^8 ≤ m := by
      rw [show 45^8=45^7*45 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 112630287*45^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 45 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 45) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=3) (by decide) (by decide)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=11) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=17) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=29) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=43) (by decide) (by decide)).pow_left _))
  have sv : sig (1*N) = 2*D := by
    have base : sig 3 = 4 := by decide
    rw [show 1*N = 3*7^c*11^d*17^e*23^f*29^g*43^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*23^f*29^g) (43^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*23^f) (29^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d) (17^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c) (11^d) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3) (7^c) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 7),
      sigSum (by norm_num : Nat.Prime 11),
      sigSum (by norm_num : Nat.Prime 17),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 29),
      sigSum (by norm_num : Nat.Prime 43)]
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
  have lim : 1*N*45^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,gap,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(1*N*m) < sig (1*N*m) := by
      have up : 1*N*m < wt (1*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 112630287 vl (by decide)
  have ratio : N*44^2 < D*45^2 := by
    have t := Nat.mul_le_mul (geomRate (show 44+1≤p by omega) a) (geomRate (show 44+1≤q by omega) b)
    have r : 44^2*(geomSum p a * geomSum q b) ≤ 45^2*(p^a*q^b) := by convert t using 1 <;> ring
    have act := Nat.mul_lt_mul_of_pos_left ab (by decide : 0<44^2)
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
  let M := 7^(c-1)*11^(d-1)*17^(e-1)*23^(f-1)*29^(g-1)*43^(h-1)*m
  have en : 1*N*m = 112630287*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 29) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 3 < x) : x.Coprime 3 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have co : (37543429*M).Coprime 3 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 112630287*M = 37543429*M*3 := by ring
  rw [rel] at ne mult tiny
  refine concludeBand rel co bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (37543429*M) := (show Odd 37543429 by decide).mul
    (((((((show Odd 7 by decide).pow.mul (show Odd 11 by decide).pow).mul (show Odd 17 by decide).pow).mul (show Odd 23 by decide).pow).mul (show Odd 29 by decide).pow).mul (show Odd 43 by decide).pow).mul ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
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
  closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false), (43, 1, false)] 45 2 (10 ^ 21) := by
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
  have en : n = 3*7^e1*11^e2*17^e3*23^e4*29^e5*43^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e1 e2 e3 e4 e5 e6 a b he1 he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := caseK
