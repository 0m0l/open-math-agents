import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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

private def limit (N D : ℕ) := max 49 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 1*N*49*(4000000*49) ∨ N≤D ∨
  let u := limit N D
  10^21 ≤ 1*N*u*(4000000*49) ∨
  D*(u+1)*(4000000*49+1) ≤ N*u*(4000000*49) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(4000000*49+1) ≤ N*u^2*(4000000*49))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 49 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 1*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 1*N) (sz : 10^21 ≤ B*49^3*(4000000*49)) :
    q ≤ 4000000*p := by
  by_contra! h
  have tq : 4000000*49 ≤ q := by omega
  have pp : 49 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 4000000*49 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 49^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<49) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 49^3 ≤ p^a*q^(b-1) := by
      have l : 49^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 49^3=49*49^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 49 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(4000000*49+1) ≤ N*p^a*(4000000*49) := by
    have t : D*(u+1)*(4000000*49+1) ≤ N*u*(4000000*49) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(4000000*49+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-4000000*49 ≤ q-4000000*49 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    49 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    1*(N*p^a)*m < 10^21 → N*p^a*m+3 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 49 n)
    (cap : 10^21 ≤ 1*(N*(49+2*n)^a)*(49+2*n) ∨
      D*(49+2*n)^2 ≤ N*(48+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 49+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (48+2*n) (by omega)
      rw [show 48+2*n+1 = 49+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (48+2*n)^2*x) eq
      have pos : 0 < (48+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-24) (by omega)
  rw [show 49+2*(k-24)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ (N*48^2 < D*49^2 → 1<Nat.gcd N D) ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧ (D<N → N*48^2 < D*49^2 → 1<Nat.gcd N D) ∧
    (N≤D ∨ D*49^2≤N*48^2 ∨ (¬ x ∣ 3 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 1*N*49^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ N*xs.prod*49^2) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ (N*x^k)*xs.prod*49^2) :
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
private lemma z_1_1_1_1_1_11_49 : safe 157068219 151289856 1 49 3 :=
  scan_sound 157068219 151289856 1 49 [(7,0),(3,0),(1442816021,44)] (by decide)
private lemma b_1_1_1_1_1_11 : barrier 157068219 151289856 1 := block (n:=3) z_1_1_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_49 : safe 157068219 151289856 2 49 3 :=
  scan_sound 157068219 151289856 2 49 [(7,0),(3,0),(21,0)] (by decide)
private lemma b_1_1_1_1_1_12 : barrier 157068219 151289856 2 := block (n:=3) z_1_1_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_13_49 : safe 157068219 151289856 3 49 3 :=
  scan_sound 157068219 151289856 3 49 [(7,0),(3,0),(5172442237181,0)] (by decide)
private lemma b_1_1_1_1_1_13 : barrier 157068219 151289856 3 := block (n:=3) z_1_1_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_14_49 : safe 157068219 151289856 4 49 3 :=
  scan_sound 157068219 151289856 4 49 [(7,0),(3,0),(33,0)] (by decide)
private lemma b_1_1_1_1_1_14 : barrier 157068219 151289856 4 := block (n:=3) z_1_1_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_15_49 : safe 157068219 151289856 5 49 3 :=
  scan_sound 157068219 151289856 5 49 [(7,0),(3,0),(21,0)] (by decide)
private lemma b_1_1_1_1_1_15 : barrier 157068219 151289856 5 := block (n:=3) z_1_1_1_1_1_15_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_16_49 : safe 157068219 151289856 6 49 3 :=
  scan_sound 157068219 151289856 6 49 [(7,0),(3,0),(530628635524816177,0)] (by decide)
private lemma b_1_1_1_1_1_16 : barrier 157068219 151289856 6 := block (n:=3) z_1_1_1_1_1_16_49 (by decide)
private lemma row_1_1_1_1_1_1 : certified 157068219 151289856 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_1_1_11
  · exact b_1_1_1_1_1_12
  · exact b_1_1_1_1_1_13
  · exact b_1_1_1_1_1_14
  · exact b_1_1_1_1_1_15
  · exact b_1_1_1_1_1_16

private lemma row_1_1_1_1_1 : certified 3341877 3151872 [47] := branch (takeCase row_1_1_1_1_1_1 (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 7309753411719479 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_1_1_2 : certified 123649449 116702208 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_1_3 : certified 4575029613 4318064640 [47] := branch (takeCase (fun _ => quick 61410653953 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_1_4 : certified 169276095681 159768474624 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (takeCase (fun _ => quick 561 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_1_5 : certified 6263215540197 5911433644032 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_1_6 : certified 231738974987289 218723044912128 [47] := branch (takeCase (fun _ => quick 903874982993269 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_1_7 : certified 8574342074529693 8092752661831680 [47] := branch (takeCase (fun _ => quick 45669203153190673 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_1 : certified 90321 82944 [37, 47] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase row_1_1_1_1_3 (takeCase row_1_1_1_1_4 (takeCase row_1_1_1_1_5 (takeCase row_1_1_1_1_6 (takeCase row_1_1_1_1_7 (capEnd (by decide)))))))))

private lemma row_1_1_1_2_1 : certified 76863171 72624384 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_2_2 : certified 2843937327 2689013376 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_2_3 : certified 105225681099 99495406080 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_2_4 : certified 3893350200663 3681331936128 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 8547 (by decide)) (takeCase (fun _ => quick 3927 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_2_5 : certified 144053957424531 136209283547904 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_2_6 : certified 5329996424707647 5039743493183616 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_2 : certified 2077383 1911168 [37, 47] := branch (takeCase row_1_1_1_2_1 (takeCase row_1_1_1_2_2 (takeCase row_1_1_1_2_3 (takeCase row_1_1_1_2_4 (takeCase row_1_1_1_2_5 (takeCase row_1_1_1_2_6 (capEnd (by decide))))))))

private lemma row_1_1_1_3_1 : certified 1767852933 1670492160 [47] := branch (takeCase (fun _ => quick 6836008393 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3_2 : certified 65410558521 61852170240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3_3 : certified 2420190665277 2288574259200 [47] := branch (takeCase (fun _ => quick 15400571172337 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_3_4 : certified 89547054615249 84677291550720 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_3_5 : certified 3313241020764213 3133059831336960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_3 : certified 47779809 43960320 [37, 47] := branch (takeCase row_1_1_1_3_1 (takeCase row_1_1_1_3_2 (takeCase row_1_1_1_3_3 (takeCase row_1_1_1_3_4 (takeCase row_1_1_1_3_5 (capEnd (by decide)))))))

private lemma row_1_1_1_4_1 : certified 40660617459 38421451008 [47] := branch (takeCase (fun _ => quick 58890335519 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4_2 : certified 1504442845983 1422604778112 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4_3 : certified 55664385301371 52637387880960 [47] := branch (takeCase (fun _ => quick 28406208911159 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_4_4 : certified 2059582256150727 1947584362686336 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_4 : certified 1098935607 1011090816 [37, 47] := branch (takeCase row_1_1_1_4_1 (takeCase row_1_1_1_4_2 (takeCase row_1_1_1_4_3 (takeCase row_1_1_1_4_4 (capEnd (by decide))))))

private lemma row_1_1_1_5_1 : certified 935194201557 883693504512 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5_2 : certified 34602185457609 32719914759168 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5_3 : certified 1280280861931533 1210660101181440 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_5 : certified 25275518961 23255092224 [37, 47] := branch (takeCase row_1_1_1_5_1 (takeCase row_1_1_1_5_2 (takeCase row_1_1_1_5_3 (capEnd (by decide)))))

private lemma row_1_1_1_6_1 : certified 21509466635811 20324950735104 [47] := branch (takeCase (fun _ => quick 109642000819247 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6_2 : certified 795850265525007 752558044323456 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_6 : certified 581336936103 534867124608 [37, 47] := branch (takeCase row_1_1_1_6_1 (takeCase row_1_1_1_6_2 (capEnd (by decide))))

private lemma row_1_1_1_7_1 : certified 494717732623653 467473867038720 [47] := branch (takeCase (fun _ => quick 6700922619704233 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_7 : certified 13370749530369 12301943869440 [37, 47] := branch (takeCase row_1_1_1_7_1 (capEnd (by decide)))

private lemma row_1_1_1 : certified 3927 3456 [23, 37, 47] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase row_1_1_1_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_11_49 : safe 2670159723 2580332544 1 49 5 :=
  scan_sound 2670159723 2580332544 1 49 [(7,0),(3,0),(27539530693,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_11 : barrier 2670159723 2580332544 1 := block (n:=5) z_1_1_2_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_12_49 : safe 2670159723 2580332544 2 49 5 :=
  scan_sound 2670159723 2580332544 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_12 : barrier 2670159723 2580332544 2 := block (n:=5) z_1_1_2_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_13_49 : safe 2670159723 2580332544 3 49 5 :=
  scan_sound 2670159723 2580332544 3 49 [(7,0),(3,0),(56820811867693,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_13 : barrier 2670159723 2580332544 3 := block (n:=5) z_1_1_2_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_14_49 : safe 2670159723 2580332544 4 49 5 :=
  scan_sound 2670159723 2580332544 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_14 : barrier 2670159723 2580332544 4 := block (n:=5) z_1_1_2_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_15_49 : safe 2670159723 2580332544 5 49 5 :=
  scan_sound 2670159723 2580332544 5 49 [(7,0),(3,0),(21,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_15 : barrier 2670159723 2580332544 5 := block (n:=5) z_1_1_2_1_1_15_49 (by decide)
private lemma b_1_1_2_1_1_16 : barrier 2670159723 2580332544 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1_1 : certified 2670159723 2580332544 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_2_1_1_11
  · exact b_1_1_2_1_1_12
  · exact b_1_1_2_1_1_13
  · exact b_1_1_2_1_1_14
  · exact b_1_1_2_1_1_15
  · exact b_1_1_2_1_1_16

private lemma row_1_1_2_1_1 : certified 56811909 53756928 [47] := branch (takeCase row_1_1_2_1_1_1 (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_1_2 : certified 2102040633 1990420992 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_1_3 : certified 77775503421 73646991360 [47] := branch (takeCase (fun _ => quick 782783166449 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_1_4 : certified 2877693626577 2724940094976 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (takeCase (fun _ => quick 561 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_1_5 : certified 106474664183349 100822784928768 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_1_6 : certified 3939562574783913 3730443043779072 [47] := branch (takeCase (fun _ => quick 2614944910650149 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_1 : certified 1535457 1414656 [37, 47] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase row_1_1_2_1_3 (takeCase row_1_1_2_1_4 (takeCase row_1_1_2_1_5 (takeCase row_1_1_2_1_6 (capEnd (by decide))))))))

private lemma row_1_1_2_2_1 : certified 1306673907 1238649216 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2_2 : certified 48346934559 45862617024 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2_3 : certified 1788836578683 1696949425920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_2_4 : certified 66186953411271 62787161355072 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 8547 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_2_5 : certified 2448917276217027 2323125002733696 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_2 : certified 35315511 32596032 [37, 47] := branch (takeCase row_1_1_2_2_1 (takeCase row_1_1_2_2_2 (takeCase row_1_1_2_2_3 (takeCase row_1_1_2_2_4 (takeCase row_1_1_2_2_5 (capEnd (by decide)))))))

private lemma row_1_1_2_3_1 : certified 30053499861 28491171840 [47] := branch (takeCase (fun _ => quick 403765924409 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3_2 : certified 1111979494857 1054923125760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3_3 : certified 41143241309709 39032905420800 [47] := branch (takeCase (fun _ => quick 53677745928161 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_3_4 : certified 1522299928459233 1444218250337280 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_3 : certified 812256753 749767680 [37, 47] := branch (takeCase row_1_1_2_3_1 (takeCase row_1_1_2_3_2 (takeCase row_1_1_2_3_3 (takeCase row_1_1_2_3_4 (capEnd (by decide))))))

private lemma row_1_1_2_4_1 : certified 691230496803 655299192192 [47] := branch (takeCase (fun _ => quick 5240835263023 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4_2 : certified 25575528381711 24263314826688 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4_3 : certified 946294550123307 897759893303040 [47] := branch (takeCase (fun _ => quick 6956686858050247 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_4 : certified 18681905319 17244715584 [37, 47] := branch (takeCase row_1_1_2_4_1 (takeCase row_1_1_2_4_2 (takeCase row_1_1_2_4_3 (capEnd (by decide)))))

private lemma row_1_1_2_5_1 : certified 15898301426469 15071883660288 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5_2 : certified 588237152779353 558056323948032 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_5 : certified 429683822337 396628517376 [37, 47] := branch (takeCase row_1_1_2_5_1 (takeCase row_1_1_2_5_2 (capEnd (by decide))))

private lemma row_1_1_2_6_1 : certified 365660932808787 346653326426496 [47] := branch (takeCase (fun _ => quick 2187197184802879 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_6 : certified 9882727913751 9122455958592 [37, 47] := branch (takeCase row_1_1_2_6_1 (capEnd (by decide)))

private lemma row_1_1_2_7_1 : certified 8410201454602101 7973026510049280 [47] := branch (takeCase (fun _ => quick 113712281596793369 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_7 : certified 227302742016273 209816487106560 [37, 47] := branch (takeCase row_1_1_2_7_1 (capEnd (by decide)))

private lemma row_1_1_2 : certified 66759 58944 [23, 37, 47] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase row_1_1_2_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_11_49 : safe 45392715291 43874058240 1 49 6 :=
  scan_sound 45392715291 43874058240 1 49 [(7,0),(3,0),(436435917941,0),(5,0),(3,0),(357845711387,0)] (by decide)
private lemma b_1_1_3_1_1_11 : barrier 45392715291 43874058240 1 := block (n:=6) z_1_1_3_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_12_49 : safe 45392715291 43874058240 2 49 6 :=
  scan_sound 45392715291 43874058240 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(33076446424993,0)] (by decide)
private lemma b_1_1_3_1_1_12 : barrier 45392715291 43874058240 2 := block (n:=6) z_1_1_3_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_13_49 : safe 45392715291 43874058240 3 49 6 :=
  scan_sound 45392715291 43874058240 3 49 [(7,0),(3,0),(1997676430401629,0),(5,0),(3,0),(2250505362755027,0)] (by decide)
private lemma b_1_1_3_1_1_13 : barrier 45392715291 43874058240 3 := block (n:=6) z_1_1_3_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_14_49 : safe 45392715291 43874058240 4 49 6 :=
  scan_sound 45392715291 43874058240 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0)] (by decide)
private lemma b_1_1_3_1_1_14 : barrier 45392715291 43874058240 4 := block (n:=6) z_1_1_3_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_15_49 : safe 45392715291 43874058240 5 49 2 :=
  scan_sound 45392715291 43874058240 5 49 [(7,0),(3,0)] (by decide)
private lemma b_1_1_3_1_1_15 : barrier 45392715291 43874058240 5 := block (n:=2) z_1_1_3_1_1_15_49 (by decide)
private lemma b_1_1_3_1_1_16 : barrier 45392715291 43874058240 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1_1 : certified 45392715291 43874058240 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_3_1_1_11
  · exact b_1_1_3_1_1_12
  · exact b_1_1_3_1_1_13
  · exact b_1_1_3_1_1_14
  · exact b_1_1_3_1_1_15
  · exact b_1_1_3_1_1_16

private lemma row_1_1_3_1_1 : certified 965802453 914042880 [47] := branch (takeCase row_1_1_3_1_1_1 (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_3_1_2 : certified 35734690761 33843640320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_1_3 : certified 1322183558157 1252238745600 [47] := branch (takeCase (fun _ => quick 15744384178657 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_1_4 : certified 48920791651809 46332857640960 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_1_5 : certified 1810069291116933 1714315756769280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_1 : certified 26102769 24053760 [37, 47] := branch (takeCase row_1_1_3_1_1 (takeCase row_1_1_3_1_2 (takeCase row_1_1_3_1_3 (takeCase row_1_1_3_1_4 (takeCase row_1_1_3_1_5 (capEnd (by decide)))))))

private lemma row_1_1_3_2_1 : certified 22213456419 21061071360 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2_2 : certified 821897887503 779813879040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2_3 : certified 30410221837611 28853667763200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_2_4 : certified 1125178207991607 1067586261477120 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_2 : certified 600363687 554238720 [37, 47] := branch (takeCase row_1_1_3_2_1 (takeCase row_1_1_3_2_2 (takeCase row_1_1_3_2_3 (takeCase row_1_1_3_2_4 (capEnd (by decide))))))

private lemma row_1_1_3_3_1 : certified 510909497637 484442726400 [47] := branch (takeCase (fun _ => quick 6407869732777 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3_2 : certified 18903651412569 17937129369600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3_3 : certified 699435102265053 663686535168000 [47] := branch (takeCase (fun _ => quick 9959801762138833 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_3 : certified 13808364801 12748492800 [37, 47] := branch (takeCase row_1_1_3_3_1 (takeCase row_1_1_3_3_2 (takeCase row_1_1_3_3_3 (capEnd (by decide)))))

private lemma row_1_1_3_4_1 : certified 11750918445651 11142220792320 [47] := branch (takeCase (fun _ => quick 167765541879359 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4_2 : certified 434783982489087 412555385652480 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_4 : certified 317592390423 293216336640 [37, 47] := branch (takeCase row_1_1_3_4_1 (takeCase row_1_1_3_4_2 (capEnd (by decide))))

private lemma row_1_1_3_5_1 : certified 270271124249973 256271116308480 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 7304624979729 6743976744960 [37, 47] := branch (takeCase row_1_1_3_5_1 (capEnd (by decide)))

private lemma row_1_1_3_6_1 : certified 6216235857749379 5894235713180160 [47] := branch (takeCase (fun _ => quick 65206759741057871 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_6 : certified 168006374533767 155111466136320 [37, 47] := branch (takeCase row_1_1_3_6_1 (capEnd (by decide)))

private lemma row_1_1_3 : certified 1134903 1002240 [23, 37, 47] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase row_1_1_3_6 (capEnd (by decide))))))))

private lemma row_1_1_4_1_1 : certified 16418641701 15538904064 [47] := branch (takeCase (fun _ => quick 57395202473 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_4_1_2 : certified 607489742937 575348368896 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_1_3 : certified 22477120488669 21288298567680 [47] := branch (takeCase (fun _ => quick 29820935458001 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_1_4 : certified 831653458080753 787667455922688 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_1 : certified 443747073 408918528 [37, 47] := branch (takeCase row_1_1_4_1_1 (takeCase row_1_1_4_1_2 (takeCase row_1_1_4_1_3 (takeCase row_1_1_4_1_4 (capEnd (by decide))))))

private lemma row_1_1_4_2_1 : certified 377628759123 358042247808 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2_2 : certified 13972264087551 13256985333312 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2_3 : certified 516973771239387 490517879496960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_2 : certified 10206182679 9422164416 [37, 47] := branch (takeCase row_1_1_4_2_1 (takeCase row_1_1_4_2_2 (takeCase row_1_1_4_2_3 (capEnd (by decide)))))

private lemma row_1_1_4_3_1 : certified 8685461459829 8235619153920 [47] := branch (takeCase (fun _ => quick 129755656009241 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3_2 : certified 321362074013673 304934635514880 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_3 : certified 234742201617 216726819840 [37, 47] := branch (takeCase row_1_1_4_3_1 (takeCase row_1_1_4_3_2 (capEnd (by decide))))

private lemma row_1_1_4_4_1 : certified 199765613576067 189419887994496 [47] := branch (takeCase (fun _ => quick 2813800764496207 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4_2 : certified 7391327702314479 7013520589690944 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 5399070637191 4984733894592 [37, 47] := branch (takeCase row_1_1_4_4_1 (takeCase row_1_1_4_4_2 (capEnd (by decide))))

private lemma row_1_1_4_5_1 : certified 4594609112249541 4356658071327744 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_5 : certified 124178624655393 114648896613888 [37, 47] := branch (takeCase row_1_1_4_5_1 (capEnd (by decide)))

private lemma row_1_1_4 : certified 19293351 17038272 [23, 37, 47] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase row_1_1_4_5 (capEnd (by decide)))))))

private lemma row_1_1_5_1_1 : certified 279116908917 264161544192 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_1_2 : certified 10327325629929 9780928754688 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_1_3 : certified 382111048307373 361901315543040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_1 : certified 7543700241 6951619584 [37, 47] := branch (takeCase row_1_1_5_1_1 (takeCase row_1_1_5_1_2 (takeCase row_1_1_5_1_3 (capEnd (by decide)))))

private lemma row_1_1_5_2_1 : certified 6419688905091 6086722247424 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2_2 : certified 237528489488367 225368900055936 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_2_3 : certified 8788554111069579 8338809478970880 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_2 : certified 173505105543 160176901248 [37, 47] := branch (takeCase row_1_1_5_2_1 (takeCase row_1_1_5_2_2 (takeCase row_1_1_5_2_3 (capEnd (by decide)))))

private lemma row_1_1_5_3_1 : certified 147652844817093 140005618421760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3_2 : certified 5463155258232441 5183892239984640 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 3990617427489 3684358379520 [37, 47] := branch (takeCase row_1_1_5_3_1 (takeCase row_1_1_5_3_2 (capEnd (by decide))))

private lemma row_1_1_5_4_1 : certified 3396015430793139 3220140230431488 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_4 : certified 91784200832247 84740532379776 [37, 47] := branch (takeCase row_1_1_5_4_1 (capEnd (by decide)))

private lemma row_1_1_5 : certified 327986967 289650816 [23, 37, 47] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase row_1_1_5_4 (capEnd (by decide))))))

private lemma row_1_1_6_1_1 : certified 4744987451589 4490746426368 [47] := branch (takeCase (fun _ => quick 2241785565065 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_1_2 : certified 175564535708793 166275795313152 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_1_3 : certified 6495887821225341 6152322604124160 [47] := branch (takeCase (fun _ => quick 69010249981552049 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_1 : certified 128242904097 118177537536 [37, 47] := branch (takeCase row_1_1_6_1_1 (takeCase row_1_1_6_1_2 (takeCase row_1_1_6_1_3 (capEnd (by decide)))))

private lemma row_1_1_6_2_1 : certified 109134711386547 103474282240896 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2_2 : certified 4037984321302239 3831271450340544 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_2 : certified 2949586794231 2723007427392 [37, 47] := branch (takeCase row_1_1_6_2_1 (takeCase row_1_1_6_2_2 (capEnd (by decide))))

private lemma row_1_1_6_3_1 : certified 2510098361890581 2380095605975040 [47] := branch (takeCase (fun _ => quick 37009459482164729 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_3 : certified 67840496267313 62634094894080 [37, 47] := branch (takeCase row_1_1_6_3_1 (capEnd (by decide)))

private lemma row_1_1_6 : certified 5575778439 4924064064 [23, 37, 47] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase row_1_1_6_3 (capEnd (by decide)))))

private lemma row_1_1_7_1_1 : certified 80664786677013 76342689423360 [47] := branch (takeCase (fun _ => quick 733719798763513 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_1_7_1_2 : certified 2984597107049481 2826688526807040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7_1 : certified 2180129369649 2009018142720 [37, 47] := branch (takeCase row_1_1_7_1_1 (takeCase row_1_1_7_1_2 (capEnd (by decide))))

private lemma row_1_1_7_2_1 : certified 1855290093571299 1759062802129920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7_2 : certified 50142975501927 46291126371840 [37, 47] := branch (takeCase row_1_1_7_2_1 (capEnd (by decide)))

private lemma row_1_1_7 : certified 94788233463 83709089280 [23, 37, 47] := branch (takeCase row_1_1_7_1 (takeCase row_1_1_7_2 (capEnd (by decide))))

private lemma row_1_1_8_1_1 : certified 1371301373509221 1297825720372224 [47] := branch (takeCase (fun _ => quick 11265476851874153 (by decide)) (capEnd (by decide)))

private lemma row_1_1_8_1 : certified 37062199284033 34153308430848 [37, 47] := branch (takeCase row_1_1_8_1_1 (capEnd (by decide)))

private lemma row_1_1_8 : certified 1611399968871 1423054517952 [23, 37, 47] := branch (takeCase row_1_1_8_1 (capEnd (by decide)))

private lemma row_1_1 : certified 231 192 [17, 23, 37, 47] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (capEnd (by decide))))))))))

private lemma row_1_2_1_1_1 : certified 36760647 34933248 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))))

private lemma row_1_2_1_1_2 : certified 1360143939 1293449472 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_1_3 : certified 50325325743 47858549760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_1_4 : certified 1862037052491 1770767260416 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 8547 (by decide)) (takeCase (fun _ => quick 3927 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_1_5 : certified 68895370942167 65518389554688 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_1_6 : certified 2549128724860179 2424180414442752 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_1 : certified 993531 919296 [37, 47] := branch (takeCase row_1_2_1_1_1 (takeCase row_1_2_1_1_2 (takeCase row_1_2_1_1_3 (takeCase row_1_2_1_1_4 (takeCase row_1_2_1_1_5 (takeCase row_1_2_1_1_6 (capEnd (by decide))))))))

private lemma row_1_2_1_2_1 : certified 845494881 804920256 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2_2 : certified 31283310597 29803231584 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2_3 : certified 1157482492089 1102740750720 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_2_4 : certified 42826852207293 40801428958752 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 8547 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_2_5 : certified 1584593531669841 1509652892655936 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_2 : certified 22851213 21182112 [37, 47] := branch (takeCase row_1_2_1_2_1 (takeCase row_1_2_1_2_2 (takeCase row_1_2_1_2_3 (takeCase row_1_2_1_2_4 (takeCase row_1_2_1_2_5 (capEnd (by decide)))))))

private lemma row_1_2_1_3_1 : certified 19446382263 18514621440 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3_2 : certified 719516143731 685528220160 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3_3 : certified 26622097318047 25365031372800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_3_4 : certified 985017600767739 938506648020480 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_3 : certified 525577899 487226880 [37, 47] := branch (takeCase row_1_2_1_3_1 (takeCase row_1_2_1_3_2 (takeCase row_1_2_1_3_3 (takeCase row_1_2_1_3_4 (capEnd (by decide))))))

private lemma row_1_2_1_4_1 : certified 447266792049 425837748672 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4_2 : certified 16548871305813 15767202957408 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4_3 : certified 612308238315081 583397715680640 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_4 : certified 12088291677 11206256544 [37, 47] := branch (takeCase row_1_2_1_4_1 (takeCase row_1_2_1_4_2 (takeCase row_1_2_1_4_3 (capEnd (by decide)))))

private lemma row_1_2_1_5_1 : certified 10287136217127 9794269675008 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5_2 : certified 380624040033699 362645721914112 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_5 : certified 278030708571 257743938816 [37, 47] := branch (takeCase row_1_2_1_5_1 (takeCase row_1_2_1_5_2 (capEnd (by decide))))

private lemma row_1_2_1_6_1 : certified 236604132993921 225268203980736 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_6_2 : certified 8754352920775077 8340851657918304 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_6 : certified 6394706297133 5928110631072 [37, 47] := branch (takeCase row_1_2_1_6_1 (takeCase row_1_2_1_6_2 (capEnd (by decide))))

private lemma row_1_2_1_7_1 : certified 5441895058860183 5181168693012480 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_7 : certified 147078244834059 136346544552960 [37, 47] := branch (takeCase row_1_2_1_7_1 (capEnd (by decide)))

private lemma row_1_2_1 : certified 43197 38304 [23, 37, 47] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase row_1_2_1_7 (capEnd (by decide)))))))))

private lemma row_1_2_2_1_1 : certified 624930999 595805952 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_2_1_2 : certified 23122446963 22060499328 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_1_3 : certified 855530537631 816254154240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_1_4 : certified 31654629892347 30201419385984 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 8547 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_1_5 : certified 1171221306016839 1117452532960512 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_1 : certified 16890027 15679104 [37, 47] := branch (takeCase row_1_2_2_1_1 (takeCase row_1_2_2_1_2 (takeCase row_1_2_2_1_3 (takeCase row_1_2_2_1_4 (takeCase row_1_2_2_1_5 (capEnd (by decide)))))))

private lemma row_1_2_2_2_1 : certified 14373412977 13728362144 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 259 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 77 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2_2 : certified 531816280149 508310672016 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2_3 : certified 19677202365513 18807856137280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 259 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_2_4 : certified 728056487523981 695891038352048 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_2 : certified 388470621 361272688 [37, 47] := branch (takeCase row_1_2_2_2_1 (takeCase row_1_2_2_2_2 (takeCase row_1_2_2_2_3 (takeCase row_1_2_2_2_4 (capEnd (by decide))))))

private lemma row_1_2_2_3_1 : certified 330588498471 315777154560 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3_2 : certified 12231774443427 11692064643840 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3_3 : certified 452575654406799 432614701747200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_3 : certified 8934824283 8309925120 [37, 47] := branch (takeCase row_1_2_2_3_1 (takeCase row_1_2_2_3_2 (takeCase row_1_2_2_3_3 (capEnd (by decide)))))

private lemma row_1_2_2_4_1 : certified 7603535464833 7262899380128 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 259 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4_2 : certified 281330812198821 268918405995792 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_4 : certified 205500958509 191128931056 [37, 47] := branch (takeCase row_1_2_2_4_1 (takeCase row_1_2_2_4_2 (capEnd (by decide))))

private lemma row_1_2_2_5_1 : certified 174881315691159 167046710568192 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5_2 : certified 6470608680572883 6185124257090688 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 4726522045707 4395966067584 [37, 47] := branch (takeCase row_1_2_2_5_1 (takeCase row_1_2_2_5_2 (capEnd (by decide))))

private lemma row_1_2_2_6_1 : certified 4022270260896657 3842074367893664 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_6 : certified 108710007051261 101107220207728 [37, 47] := branch (takeCase row_1_2_2_6_1 (capEnd (by decide)))

private lemma row_1_2_2 : certified 734349 653296 [23, 37, 47] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase row_1_2_2_6 (capEnd (by decide))))))))

private lemma row_1_2_3_1_1 : certified 10623826983 10130641920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_1_2 : certified 393081598371 375100346880 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_1_3 : certified 14544019139727 13878979430400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_1_4 : certified 538128708169899 513522505520640 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_1 : certified 287130459 266595840 [37, 47] := branch (takeCase row_1_2_3_1_1 (takeCase row_1_2_3_1_2 (takeCase row_1_2_3_1_3 (takeCase row_1_2_3_1_4 (capEnd (by decide))))))

private lemma row_1_2_3_2_1 : certified 244348020609 233426874240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2_2 : certified 9040876762533 8642937159360 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2_3 : certified 334512440213721 319794817708800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_2 : certified 6604000557 6142812480 [37, 47] := branch (takeCase row_1_2_3_2_1 (takeCase row_1_2_3_2_2 (takeCase row_1_2_3_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_3_1 : certified 5620004474007 5369240217600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3_2 : certified 207940165538259 198803183846400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_3_3 : certified 7693786124915583 7355859098112000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_3 : certified 151892012811 141295795200 [37, 47] := branch (takeCase row_1_2_3_3_1 (takeCase row_1_2_3_3_2 (takeCase row_1_2_3_3_3 (capEnd (by decide)))))

private lemma row_1_2_3_4_1 : certified 129260102902161 123492947114880 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4_2 : certified 4782623807379957 4572488857648320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 3493516294653 3249814397760 [37, 47] := branch (takeCase row_1_2_3_4_1 (takeCase row_1_2_3_4_2 (capEnd (by decide))))

private lemma row_1_2_3_5_1 : certified 2972982366749703 2840338205752320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_5 : certified 80350874777019 74745742256640 [37, 47] := branch (takeCase row_1_2_3_5_1 (capEnd (by decide)))

private lemma row_1_2_3 : certified 12483933 11108160 [23, 37, 47] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase row_1_2_3_5 (capEnd (by decide)))))))

private lemma row_1_2_4_1_1 : certified 180605058711 172222853376 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_1_2 : certified 6682387172307 6376777755264 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_1_3 : certified 247248325375359 235945309125120 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_1 : certified 4881217803 4532180352 [37, 47] := branch (takeCase row_1_2_4_1_1 (takeCase row_1_2_4_1_2 (takeCase row_1_2_4_1_3 (capEnd (by decide)))))

private lemma row_1_2_4_2_1 : certified 4153916350353 3968301579872 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 259 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2_2 : certified 153694904963061 146931587444208 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2_3 : certified 5686711483633257 5436573164424640 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 112268009469 104428988944 [37, 47] := branch (takeCase row_1_2_4_2_1 (takeCase row_1_2_4_2_2 (takeCase row_1_2_4_2_3 (capEnd (by decide)))))

private lemma row_1_2_4_3_1 : certified 95540076058119 91278112289280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3_2 : certified 3534982814150403 3379692210289920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_3 : certified 2582164217787 2402055586560 [37, 47] := branch (takeCase row_1_2_4_3_1 (takeCase row_1_2_4_3_2 (capEnd (by decide))))

private lemma row_1_2_4_4_1 : certified 2197421749336737 2099403758605664 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_4 : certified 59389777009101 55247467331728 [37, 47] := branch (takeCase row_1_2_4_4_1 (capEnd (by decide)))

private lemma row_1_2_4 : certified 212226861 188840848 [23, 37, 47] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase row_1_2_4_4 (capEnd (by decide))))))

private lemma row_1_2_5_1_1 : certified 3070285998087 2927790448128 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_5_1_2 : certified 113600581929219 108405293697792 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_1_3 : certified 4203221531381103 4011072913935360 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_1 : certified 82980702651 77047117056 [37, 47] := branch (takeCase row_1_2_5_1_1 (takeCase row_1_2_5_1_2 (takeCase row_1_2_5_1_3 (capEnd (by decide)))))

private lemma row_1_2_5_2_1 : certified 70616577956001 67461171575616 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2_2 : certified 2612813384372037 2497838642286624 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_2 : certified 1908556160973 1775293988832 [37, 47] := branch (takeCase row_1_2_5_2_1 (takeCase row_1_2_5_2_2 (capEnd (by decide))))

private lemma row_1_2_5_3_1 : certified 1624181292988023 1551728937507840 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_3 : certified 43896791702379 40834972039680 [37, 47] := branch (takeCase row_1_2_5_3_1 (capEnd (by decide)))

private lemma row_1_2_5 : certified 3607856637 3210296544 [23, 37, 47] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase row_1_2_5_3 (capEnd (by decide)))))

private lemma row_1_2_6_1_1 : certified 52194861967479 49772439558912 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_2_6_1_2 : certified 1931209892796723 1842890064720768 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6_1 : certified 1410671945067 1309801041024 [37, 47] := branch (takeCase row_1_2_6_1_1 (takeCase row_1_2_6_1_2 (capEnd (by decide))))

private lemma row_1_2_6_2_1 : certified 1200481825252017 1146839961503264 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6_2 : certified 32445454736541 30179998986928 [37, 47] := branch (takeCase row_1_2_6_2_1 (capEnd (by decide)))

private lemma row_1_2_6 : certified 61333562829 54575043376 [23, 37, 47] := branch (takeCase row_1_2_6_1 (takeCase row_1_2_6_2 (capEnd (by decide))))

private lemma row_1_2_7_1_1 : certified 887312653447143 846131474442240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_7_1 : certified 23981423066139 22266617748480 [37, 47] := branch (takeCase row_1_2_7_1_1 (capEnd (by decide)))

private lemma row_1_2_7 : certified 1042670568093 927775739520 [23, 37, 47] := branch (takeCase row_1_2_7_1 (capEnd (by decide)))

private lemma row_1_2 : certified 2541 2128 [17, 23, 37, 47] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_11_49 : safe 19005254499 18457362432 1 49 10 :=
  scan_sound 19005254499 18457362432 1 49 [(7,0),(3,0),(60867956093,0),(5,0),(3,0),(209219300243,0),(183,0),(3,0),(5,0),(51,0)] (by decide)
private lemma b_1_3_1_1_1_11 : barrier 19005254499 18457362432 1 := block (n:=10) z_1_3_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_12_49 : safe 19005254499 18457362432 2 49 10 :=
  scan_sound 19005254499 18457362432 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(5966108386441,0),(183,0),(3,0),(5,0),(21,0)] (by decide)
private lemma b_1_3_1_1_1_12 : barrier 19005254499 18457362432 2 := block (n:=10) z_1_3_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_13_49 : safe 19005254499 18457362432 3 49 10 :=
  scan_sound 19005254499 18457362432 3 49 [(7,0),(3,0),(20343320466341,0),(5,0),(3,0),(40563308693003,0),(183,0),(3,0),(5,0),(51,0)] (by decide)
private lemma b_1_3_1_1_1_13 : barrier 19005254499 18457362432 3 := block (n:=10) z_1_3_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_14_49 : safe 19005254499 18457362432 4 49 10 :=
  scan_sound 19005254499 18457362432 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(183,0),(3,0),(5,0),(43764619319087761,0)] (by decide)
private lemma b_1_3_1_1_1_14 : barrier 19005254499 18457362432 4 := block (n:=10) z_1_3_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_15_49 : safe 19005254499 18457362432 5 49 7 :=
  scan_sound 19005254499 18457362432 5 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(1281,0)] (by decide)
private lemma b_1_3_1_1_1_15 : barrier 19005254499 18457362432 5 := block (n:=7) z_1_3_1_1_1_15_49 (by decide)
private lemma b_1_3_1_1_1_16 : barrier 19005254499 18457362432 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1_1 : certified 19005254499 18457362432 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_3_1_1_1_11
  · exact b_1_3_1_1_1_12
  · exact b_1_3_1_1_1_13
  · exact b_1_3_1_1_1_14
  · exact b_1_3_1_1_1_15
  · exact b_1_3_1_1_1_16

private lemma row_1_3_1_1_1 : certified 404367117 384528384 [47] := branch (takeCase row_1_3_1_1_1_1 (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_1_2 : certified 14961583329 14237669376 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_1_3 : certified 553578583173 526803886080 [47] := branch (takeCase (fun _ => quick 7776164288713 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_1_4 : certified 20482407577401 19491753904128 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_1_5 : certified 757849080363837 721194904571904 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_1 : certified 10928841 10119168 [37, 47] := branch (takeCase row_1_3_1_1_1 (takeCase row_1_3_1_1_2 (takeCase row_1_3_1_1_3 (takeCase row_1_3_1_1_4 (takeCase row_1_3_1_1_5 (capEnd (by decide)))))))

private lemma row_1_3_1_2_1 : certified 9300443691 8860174848 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2_2 : certified 344116416567 328059631872 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2_3 : certified 12732307412979 12138439541760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_2_4 : certified 471095374280223 449122496207616 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_2 : certified 251363343 233162496 [37, 47] := branch (takeCase row_1_3_1_2_1 (takeCase row_1_3_1_2_2 (takeCase row_1_3_1_2_3 (takeCase row_1_3_1_2_4 (capEnd (by decide))))))

private lemma row_1_3_1_3_1 : certified 213910204893 203800043520 [47] := branch (takeCase (fun _ => quick 2914057497553 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3_2 : certified 7914677581041 7545964769280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3_3 : certified 292843070498517 279206059622400 [47] := branch (takeCase (fun _ => quick 126925639709497 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_3 : certified 5781356889 5363159040 [37, 47] := branch (takeCase row_1_3_1_3_1 (takeCase row_1_3_1_3_2 (takeCase row_1_3_1_3_3 (capEnd (by decide)))))

private lemma row_1_3_1_4_1 : certified 4919934712539 4687417022976 [47] := branch (takeCase (fun _ => quick 2373090679895 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4_2 : certified 182037584363943 173557782929664 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4_3 : certified 6735390621465891 6421761321477120 [47] := branch (takeCase (fun _ => quick 56232625729366319 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_4 : certified 132971208447 123353079552 [37, 47] := branch (takeCase row_1_3_1_4_1 (takeCase row_1_3_1_4_2 (takeCase row_1_3_1_4_3 (capEnd (by decide)))))

private lemma row_1_3_1_5_1 : certified 113158498388397 107810607550464 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5_2 : certified 4186864440370689 3991829600618496 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 3058337794281 2837121251328 [37, 47] := branch (takeCase row_1_3_1_5_1 (takeCase row_1_3_1_5_2 (capEnd (by decide))))

private lemma row_1_3_1_6_1 : certified 2602645462933131 2479643989682688 [47] := branch (takeCase (fun _ => quick 31671546722316263 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_6 : certified 70341769268463 65253789202176 [37, 47] := branch (takeCase row_1_3_1_6_1 (capEnd (by decide)))

private lemma row_1_3_1 : certified 475167 421632 [23, 37, 47] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase row_1_3_1_6 (capEnd (by decide))))))))

private lemma row_1_3_2_1_1 : certified 6874240989 6558345216 [47] := branch (takeCase (fun _ => quick 41221238225 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_1_2 : certified 254346916593 242831361024 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_1_3 : certified 9410835913941 8984932945920 [47] := branch (takeCase (fun _ => quick 62186441491769 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_1_4 : certified 348200928815817 332442691587072 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_1 : certified 185790297 172588032 [37, 47] := branch (takeCase row_1_3_2_1_1 (takeCase row_1_3_2_1_2 (takeCase row_1_3_2_1_3 (takeCase row_1_3_2_1_4 (capEnd (by decide))))))

private lemma row_1_3_2_2_1 : certified 158107542747 151115204352 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2_2 : certified 5849979081639 5595239276928 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2_3 : certified 216449226020643 207027829962240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_2_4 : certified 8008621362763791 7660033685318784 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_2 : certified 4273176831 3976715904 [37, 47] := branch (takeCase row_1_3_2_2_1 (takeCase row_1_3_2_2_2 (takeCase row_1_3_2_2_3 (takeCase row_1_3_2_2_4 (capEnd (by decide))))))

private lemma row_1_3_2_3_1 : certified 3636473483181 3475922964480 [47] := branch (takeCase (fun _ => quick 17732851576769 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3_2 : certified 134549518877697 128700621342720 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3_3 : certified 4978332198474789 4762014461337600 [47] := branch (takeCase (fun _ => quick 38943024959875241 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_3 : certified 98283067113 91471656960 [37, 47] := branch (takeCase row_1_3_2_3_1 (takeCase row_1_3_2_3_2 (takeCase row_1_3_2_3_3 (capEnd (by decide)))))

private lemma row_1_3_2_4_1 : certified 83638890113163 79946501447424 [47] := branch (takeCase (fun _ => quick 336163057020391 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4_2 : certified 3094638934187031 2960124408855936 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 2260510543599 2103855301248 [37, 47] := branch (takeCase row_1_3_2_4_1 (takeCase row_1_3_2_4_2 (capEnd (by decide))))

private lemma row_1_3_2_5_1 : certified 1923694472602749 1838769806555136 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_5 : certified 51991742502777 48388679119872 [37, 47] := branch (takeCase row_1_3_2_5_1 (capEnd (by decide)))

private lemma row_1_3_2 : certified 8077839 7191168 [23, 37, 47] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase row_1_3_2_5 (capEnd (by decide)))))))

private lemma row_1_3_3_1_1 : certified 116862096813 111513231360 [47] := branch (takeCase (fun _ => quick 1218278396353 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_1_2 : certified 4323897582081 4128924119040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_1_3 : certified 159984210536997 152773126963200 [47] := branch (takeCase (fun _ => quick 859683352386217 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_1_4 : certified 5919415789868889 5652608632197120 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_1 : certified 3158435049 2934558720 [37, 47] := branch (takeCase row_1_3_3_1_1 (takeCase row_1_3_3_1_2 (takeCase row_1_3_3_1_3 (takeCase row_1_3_3_1_4 (capEnd (by decide))))))

private lemma row_1_3_3_2_1 : certified 2687828226699 2569450705920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2_2 : certified 99449644387863 95137293242880 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2_3 : certified 3679636842350931 3520147467110400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 72644006127 67617123840 [37, 47] := branch (takeCase row_1_3_3_2_1 (takeCase row_1_3_3_2_2 (takeCase row_1_3_3_2_3 (capEnd (by decide)))))

private lemma row_1_3_3_3_1 : certified 61820049214077 59102012620800 [47] := branch (takeCase (fun _ => quick 376717186524337 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3_2 : certified 2287341820920849 2188329783091200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_3 : certified 1670812140921 1555316121600 [37, 47] := branch (takeCase row_1_3_3_3_1 (takeCase row_1_3_3_3_2 (capEnd (by decide))))

private lemma row_1_3_3_4_1 : certified 1421861131923771 1359350936663040 [47] := branch (takeCase (fun _ => quick 17870193602066039 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_4 : certified 38428679241183 35772393070080 [37, 47] := branch (takeCase row_1_3_3_4_1 (capEnd (by decide)))

private lemma row_1_3_3 : certified 137323263 122273280 [23, 37, 47] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase row_1_3_3_4 (capEnd (by decide))))))

private lemma row_1_3_4_1_1 : certified 1986655645821 1895746295808 [47] := branch (takeCase (fun _ => quick 2720938337969 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_4_1_2 : certified 73506258895377 70192501005312 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_1_3 : certified 2719731579128949 2597172425256960 [47] := branch (takeCase (fun _ => quick 10716881514793241 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_1 : certified 53693395833 49888060416 [37, 47] := branch (takeCase row_1_3_4_1_1 (takeCase row_1_3_4_1_2 (takeCase row_1_3_4_1_3 (capEnd (by decide)))))

private lemma row_1_3_4_2_1 : certified 45693079853883 43681154232576 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2_2 : certified 1690643954593671 1617352210664064 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_2 : certified 1234948104159 1149504058752 [37, 47] := branch (takeCase row_1_3_4_2_1 (takeCase row_1_3_4_2_2 (capEnd (by decide))))

private lemma row_1_3_4_3_1 : certified 1050940836639309 1004745536778240 [47] := branch (takeCase (fun _ => quick 15572790480714401 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_3 : certified 28403806395657 26440672020480 [37, 47] := branch (takeCase row_1_3_4_3_1 (capEnd (by decide)))

private lemma row_1_3_4 : certified 2334495471 2078669184 [23, 37, 47] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase row_1_3_4_3 (capEnd (by decide)))))

private lemma row_1_3_5_1_1 : certified 33773145978957 32227708391424 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_3_5_1_2 : certified 1249606401221409 1193273308071936 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_1 : certified 912787729161 848097589248 [37, 47] := branch (takeCase row_1_3_5_1_1 (takeCase row_1_3_5_1_2 (capEnd (by decide))))

private lemma row_1_3_5_2_1 : certified 776782357516011 742580114185728 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_2 : certified 20994117770703 19541581952256 [37, 47] := branch (takeCase row_1_3_5_2_1 (capEnd (by decide)))

private lemma row_1_3_5 : certified 39686423007 35337399552 [23, 37, 47] := branch (takeCase row_1_3_5_1 (takeCase row_1_3_5_2 (capEnd (by decide))))

private lemma row_1_3_6_1_1 : certified 574143481642269 547871064016896 [47] := branch (takeCase (fun _ => quick 7224998595863441 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6_1 : certified 15517391395737 14417659579392 [37, 47] := branch (takeCase row_1_3_6_1_1 (capEnd (by decide)))

private lemma row_1_3_6 : certified 674669191119 600735815808 [23, 37, 47] := branch (takeCase row_1_3_6_1 (capEnd (by decide)))

private lemma row_1_3 : certified 27951 23424 [17, 23, 37, 47] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (capEnd (by decide))))))))

private lemma row_1_4_1_1_1 : certified 4448038287 4230074880 [47] := branch (takeCase (fun _ => quick 32696350787 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_1_2 : certified 164577416619 156624088320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_1_3 : certified 6089364414903 5795202585600 [47] := branch (takeCase (fun _ => quick 20614510521083 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_1_4 : certified 225306483351411 214422606984960 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_1_5 : certified 8336339884002207 7933636569761280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_1 : certified 120217251 111317760 [37, 47] := branch (takeCase row_1_4_1_1_1 (takeCase row_1_4_1_1_2 (takeCase row_1_4_1_1_3 (takeCase row_1_4_1_1_4 (takeCase row_1_4_1_1_5 (capEnd (by decide)))))))

private lemma row_1_4_1_2_1 : certified 102304880601 97467975360 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2_2 : certified 3785280582237 3608880035040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2_3 : certified 140055381542769 133531126243200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2_4 : certified 5182049117082453 4940654235945120 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_2 : certified 2764996773 2564946720 [37, 47] := branch (takeCase row_1_4_1_2_1 (takeCase row_1_4_1_2_2 (takeCase row_1_4_1_2_3 (takeCase row_1_4_1_2_4 (capEnd (by decide))))))

private lemma row_1_4_1_3_1 : certified 2353012253823 2241939686400 [47] := branch (takeCase (fun _ => quick 1032935743763 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3_2 : certified 87061453391451 83010766809600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3_3 : certified 3221273775483687 3071457370368000 [47] := branch (takeCase (fun _ => quick 35874468246474827 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_3 : certified 63594925779 58998412800 [37, 47] := branch (takeCase row_1_4_1_3_1 (takeCase row_1_4_1_3_2 (takeCase row_1_4_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_4_1 : certified 54119281837929 51564789040320 [47] := branch (takeCase (fun _ => quick 235885930281061 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4_2 : certified 2002413428003373 1909254162624480 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 1462683292917 1356968132640 [37, 47] := branch (takeCase row_1_4_1_4_1 (takeCase row_1_4_1_4_2 (capEnd (by decide))))

private lemma row_1_4_1_5_1 : certified 1244743482272367 1185990324180480 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_5 : certified 33641715737091 31210271688960 [37, 47] := branch (takeCase row_1_4_1_5_1 (capEnd (by decide)))

private lemma row_1_4_1 : certified 5226837 4638240 [23, 37, 47] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase row_1_4_1_5 (capEnd (by decide)))))))

private lemma row_1_4_2_1_1 : certified 75616650879 72146277120 [47] := branch (takeCase (fun _ => quick 617025967891 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_2_1_2 : certified 2797816082523 2671310839680 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_1_3 : certified 103519195053351 98840399654400 [47] := branch (takeCase (fun _ => quick 574824042817099 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_1_4 : certified 3830210216973987 3657096685799040 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_1 : certified 2043693267 1898586240 [37, 47] := branch (takeCase row_1_4_2_1_1 (takeCase row_1_4_2_1_2 (takeCase row_1_4_2_1_3 (takeCase row_1_4_2_1_4 (capEnd (by decide))))))

private lemma row_1_4_2_2_1 : certified 1739182970217 1662370468640 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 259 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2_2 : certified 64349769898029 61551453930960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2_3 : certified 2380941486227073 2277447542036800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_2 : certified 47004945141 43746591280 [37, 47] := branch (takeCase row_1_4_2_2_1 (takeCase row_1_4_2_2_2 (takeCase row_1_4_2_2_3 (capEnd (by decide)))))

private lemma row_1_4_2_3_1 : certified 40001208314991 38237526873600 [47] := branch (takeCase (fun _ => quick 203564410368739 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3_2 : certified 1480044707654667 1415794745030400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_3 : certified 1081113738243 1006250707200 [37, 47] := branch (takeCase row_1_4_2_3_1 (takeCase row_1_4_2_3_2 (capEnd (by decide))))

private lemma row_1_4_2_4_1 : certified 920027791244793 879466124187680 [47] := branch (takeCase (fun _ => quick 5958992497018133 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_4 : certified 24865615979589 23143845373360 [37, 47] := branch (takeCase row_1_4_2_4_1 (capEnd (by decide)))

private lemma row_1_4_2 : certified 88856229 79107760 [23, 37, 47] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase row_1_4_2_4 (capEnd (by decide))))))

private lemma row_1_4_3_1_1 : certified 1285483064943 1226721715200 [47] := branch (takeCase (fun _ => quick 12897713903843 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_3_1_2 : certified 47562873402891 45420985612800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_1_3 : certified 1759826315906967 1680608749824000 [47] := branch (takeCase (fun _ => quick 4905419556437147 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_1 : certified 34742785539 32282150400 [37, 47] := branch (takeCase row_1_4_3_1_1 (takeCase row_1_4_3_1_2 (takeCase row_1_4_3_1_3 (capEnd (by decide)))))

private lemma row_1_4_3_2_1 : certified 29566110493689 28265712854400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2_2 : certified 1093946088266493 1046575210161600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_2 : certified 799084067397 743834548800 [37, 47] := branch (takeCase row_1_4_3_2_1 (takeCase row_1_4_3_2_2 (capEnd (by decide))))

private lemma row_1_4_3_3_1 : certified 680020541354847 650162509056000 [47] := branch (takeCase (fun _ => quick 2082881906489267 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_3 : certified 18378933550131 17109539712000 [37, 47] := branch (takeCase row_1_4_3_3_1 (capEnd (by decide)))

private lemma row_1_4_3 : certified 1510555893 1345089600 [23, 37, 47] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase row_1_4_3_3 (capEnd (by decide)))))

private lemma row_1_4_4_1_1 : certified 21853212104031 20854504162560 [47] := branch (takeCase (fun _ => quick 150466181500339 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_4_4_1_2 : certified 808568847849147 772165456755840 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_1 : certified 590627354163 548802741120 [37, 47] := branch (takeCase row_1_4_4_1_1 (takeCase row_1_4_4_1_2 (capEnd (by decide))))

private lemma row_1_4_4_2_1 : certified 502623878392713 480522533412320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_2 : certified 13584429145749 12645329826640 [37, 47] := branch (takeCase row_1_4_4_2_1 (capEnd (by decide)))

private lemma row_1_4_4 : certified 25679450181 22866780880 [23, 37, 47] := branch (takeCase row_1_4_4_1 (takeCase row_1_4_4_2 (capEnd (by decide))))

private lemma row_1_4_5_1_1 : certified 371504605768527 354526805767680 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5_1 : certified 10040665020771 9329652783360 [37, 47] := branch (takeCase row_1_4_5_1_1 (capEnd (by decide)))

private lemma row_1_4_5_2_1 : certified 8544605932676121 8168888482896960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5_2 : certified 230935295477733 214970749549920 [37, 47] := branch (takeCase row_1_4_5_2_1 (capEnd (by decide)))

private lemma row_1_4_5 : certified 436550653077 388735532640 [23, 37, 47] := branch (takeCase row_1_4_5_1 (takeCase row_1_4_5_2 (capEnd (by decide))))

private lemma row_1_4_6_1_1 : certified 6315578298064959 6026955933054720 [47] := branch (takeCase (fun _ => quick 90569726503559251 (by decide)) (capEnd (by decide)))

private lemma row_1_4_6_1 : certified 170691305353107 158604103501440 [37, 47] := branch (takeCase row_1_4_6_1_1 (capEnd (by decide)))

private lemma row_1_4_6 : certified 7421361102309 6608504312560 [23, 37, 47] := branch (takeCase row_1_4_6_1 (capEnd (by decide)))

private lemma row_1_4 : certified 307461 257680 [17, 23, 37, 47] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (capEnd (by decide))))))))

private lemma row_1_5_1_1_1 : certified 48928421157 46531086336 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 13209 (by decide)) (takeCase (fun _ => quick 8547 (by decide)) (capEnd (by decide))))))

private lemma row_1_5_1_1_2 : certified 1810351582809 1722874696704 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 28749 (by decide)) (takeCase (fun _ => quick 13209 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_1_3 : certified 66983008563933 63747588280320 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 28749 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_1_4 : certified 2478371316865521 2358661990874112 [47] := branch (takeCase (fun _ => quick 8547 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_1 : certified 1322389761 1224502272 [37, 47] := branch (takeCase row_1_5_1_1_1 (takeCase row_1_5_1_1_2 (takeCase row_1_5_1_1_3 (takeCase row_1_5_1_1_4 (capEnd (by decide))))))

private lemma row_1_5_1_2_1 : certified 1125353686611 1072153780992 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 13209 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2_2 : certified 41638086404607 39697904469888 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 28749 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2_3 : certified 1540609196970459 1468850679959040 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_2 : certified 30414964503 28214573184 [37, 47] := branch (takeCase row_1_5_1_2_1 (takeCase row_1_5_1_2_2 (takeCase row_1_5_1_2_3 (capEnd (by decide)))))

private lemma row_1_5_1_3_1 : certified 25883134792053 24661475758080 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3_2 : certified 957675987305961 913123589253120 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_3 : certified 699544183569 648986204160 [37, 47] := branch (takeCase row_1_5_1_3_1 (takeCase row_1_5_1_3_2 (capEnd (by decide))))

private lemma row_1_5_1_4_1 : certified 595312100217219 567215881231104 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_4 : certified 16089516222087 14926733716608 [37, 47] := branch (takeCase row_1_5_1_4_1 (capEnd (by decide)))

private lemma row_1_5_1 : certified 57495207 51020928 [23, 37, 47] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase row_1_5_1_4 (capEnd (by decide))))))

private lemma row_1_5_2_1_1 : certified 831783159669 793613528064 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 13209 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_2_1_2 : certified 30775976907753 29384585104896 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 28749 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_1_3 : certified 1138711145586861 1087250533447680 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_1 : certified 22480625937 20884566528 [37, 47] := branch (takeCase row_1_5_2_1_1 (takeCase row_1_5_2_1_2 (takeCase row_1_5_2_1_3 (capEnd (by decide)))))

private lemma row_1_5_2_2_1 : certified 19131012672387 18286178375808 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2_2 : certified 707847468878319 677069815125312 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_2 : certified 517054396551 481215220416 [37, 47] := branch (takeCase row_1_5_2_2_1 (takeCase row_1_5_2_2_2 (capEnd (by decide))))

private lemma row_1_5_2_3_1 : certified 440013291464901 420615169873920 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_3 : certified 11892251120673 11068820259840 [37, 47] := branch (takeCase row_1_5_2_3_1 (capEnd (by decide)))

private lemma row_1_5_2 : certified 977418519 870190272 [23, 37, 47] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase row_1_5_2_3 (capEnd (by decide)))))

private lemma row_1_5_3_1_1 : certified 14140313714373 13494015037440 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_5_3_1_2 : certified 523191607431801 499633662044160 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_1 : certified 382170640929 355105658880 [37, 47] := branch (takeCase row_1_5_3_1_1 (takeCase row_1_5_3_1_2 (capEnd (by decide))))

private lemma row_1_5_3_2_1 : certified 325227215430579 310924596487680 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_2 : certified 8789924741367 8182226223360 [37, 47] := branch (takeCase row_1_5_3_2_1 (capEnd (by decide)))

private lemma row_1_5_3_3_1 : certified 7480225954903317 7151827969843200 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_3 : certified 202168269051441 188205999206400 [37, 47] := branch (takeCase row_1_5_3_3_1 (capEnd (by decide)))

private lemma row_1_5_3 : certified 16616114823 14796069120 [23, 37, 47] := branch (takeCase row_1_5_3_1 (takeCase row_1_5_3_2 (takeCase row_1_5_3_3 (capEnd (by decide)))))

private lemma row_1_5_4_1_1 : certified 240385333144341 229400840696832 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4_1 : certified 6496900895793 6036864228864 [37, 47] := branch (takeCase row_1_5_4_1_1 (capEnd (by decide)))

private lemma row_1_5_4_2_1 : certified 5528862662319843 5285777704389504 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4_2 : certified 149428720603239 139099413273408 [37, 47] := branch (takeCase row_1_5_4_2_1 (capEnd (by decide)))

private lemma row_1_5_4 : certified 282473951991 251536009536 [23, 37, 47] := branch (takeCase row_1_5_4_1 (takeCase row_1_5_4_2 (capEnd (by decide))))

private lemma row_1_5_5_1_1 : certified 4086550663453797 3899816876906496 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_5_1 : certified 110447315228481 102626759918592 [37, 47] := branch (takeCase row_1_5_5_1_1 (capEnd (by decide)))

private lemma row_1_5_5 : certified 4802057183847 4276114996608 [23, 37, 47] := branch (takeCase row_1_5_5_1 (capEnd (by decide)))

private lemma row_1_5 : certified 3382071 2834496 [17, 23, 37, 47] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (capEnd (by decide)))))))

private lemma row_1_6_1_1_1 : certified 538212632727 511842212352 [47] := branch (takeCase (fun _ => quick 6277556414363 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_6_1_1_2 : certified 19913867410899 18951631388928 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_1_3 : certified 736813094203263 701223830922240 [47] := branch (takeCase (fun _ => quick 7199367023686163 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_1 : certified 14546287371 13469531904 [37, 47] := branch (takeCase row_1_6_1_1_1 (takeCase row_1_6_1_1_2 (takeCase row_1_6_1_1_3 (capEnd (by decide)))))

private lemma row_1_6_1_2_1 : certified 12378890552721 11793697642944 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2_2 : certified 458018950450677 436677173253216 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_2 : certified 334564609533 310360464288 [37, 47] := branch (takeCase row_1_6_1_2_1 (takeCase row_1_6_1_2_2 (capEnd (by decide))))

private lemma row_1_6_1_3_1 : certified 284714482712583 271276372546560 [47] := branch (takeCase (fun _ => quick 3286592317670123 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_3 : certified 7694986019259 7138851909120 [37, 47] := branch (takeCase row_1_6_1_3_1 (capEnd (by decide)))

private lemma row_1_6_1_4_1 : certified 6548433102389409 6239377895329728 [47] := branch (takeCase (fun _ => quick 53301284548398157 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_4 : certified 176984678442957 164194155140256 [37, 47] := branch (takeCase row_1_6_1_4_1 (capEnd (by decide)))

private lemma row_1_6_1 : certified 632447277 561230496 [23, 37, 47] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase row_1_6_1_3 (takeCase row_1_6_1_4 (capEnd (by decide))))))

private lemma row_1_6_2_1_1 : certified 9149614756359 8729753288448 [47] := branch (takeCase (fun _ => quick 115209264531691 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_1_2 : certified 338535745985283 323230602022272 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_1 : certified 247286885307 229730349696 [37, 47] := branch (takeCase row_1_6_2_1_1 (takeCase row_1_6_2_1_2 (capEnd (by decide))))

private lemma row_1_6_2_2_1 : certified 210441139396257 201148065354656 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_2_2 : certified 7786322157661509 7447771788263184 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_2 : certified 5687598362061 5293370140912 [37, 47] := branch (takeCase row_1_6_2_2_1 (takeCase row_1_6_2_2_2 (capEnd (by decide))))

private lemma row_1_6_2_3_1 : certified 4840146206113911 4626769242877440 [47] := branch (takeCase (fun _ => quick 21668488595705659 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_3 : certified 130814762327403 121757085338880 [37, 47] := branch (takeCase row_1_6_2_3_1 (capEnd (by decide)))

private lemma row_1_6_2 : certified 10751603709 9572097904 [23, 37, 47] := branch (takeCase row_1_6_2_1 (takeCase row_1_6_2_2 (takeCase row_1_6_2_3 (capEnd (by decide)))))

private lemma row_1_6_3_1_1 : certified 155543450858103 148434241582080 [47] := branch (takeCase (fun _ => quick 2047588932052283 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_6_3_1_2 : certified 5755107681749811 5495973102789120 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3_1 : certified 4203877050219 3906164252160 [37, 47] := branch (takeCase row_1_6_3_1_1 (takeCase row_1_6_3_1_2 (capEnd (by decide))))

private lemma row_1_6_3_2_1 : certified 3577499369736369 3420172316453760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3_2 : certified 96689172155037 90004534643520 [37, 47] := branch (takeCase row_1_6_3_2_1 (capEnd (by decide)))

private lemma row_1_6_3 : certified 182777263053 162756843840 [23, 37, 47] := branch (takeCase row_1_6_3_1 (takeCase row_1_6_3_2 (capEnd (by decide))))

private lemma row_1_6_4_1_1 : certified 2644238664587751 2523410542573824 [47] := branch (takeCase (fun _ => quick 19706165607017611 (by decide)) (capEnd (by decide)))

private lemma row_1_6_4_1 : certified 71465909853723 66405540594048 [37, 47] := branch (takeCase row_1_6_4_1_1 (capEnd (by decide)))

private lemma row_1_6_4 : certified 3107213471901 2766897524752 [23, 37, 47] := branch (takeCase row_1_6_4_1 (capEnd (by decide)))

private lemma row_1_6 : certified 37202781 31179472 [17, 23, 37, 47] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (capEnd (by decide))))))

private lemma row_1_7_1_1_1 : certified 5920338959997 5630264598528 [47] := branch (takeCase (fun _ => quick 14345366634673 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_1_2 : certified 219052541519889 208467955003392 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_1_3 : certified 8104944036235893 7713462499983360 [47] := branch (takeCase (fun _ => quick 8307829866394393 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_1 : certified 160009161081 148164857856 [37, 47] := branch (takeCase row_1_7_1_1_1 (takeCase row_1_7_1_1_2 (takeCase row_1_7_1_1_3 (capEnd (by decide)))))

private lemma row_1_7_1_2_1 : certified 136167796079931 129730680124416 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_2_2 : certified 5038208454957447 4803449129869824 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_2 : certified 3680210704863 3413965266432 [37, 47] := branch (takeCase row_1_7_1_2_1 (takeCase row_1_7_1_2_2 (capEnd (by decide))))

private lemma row_1_7_1_3_1 : certified 3131859309838413 2984040237219840 [47] := branch (takeCase (fun _ => quick 5145045925164193 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_3 : certified 84644846211849 78527374663680 [37, 47] := branch (takeCase row_1_7_1_3_1 (capEnd (by decide)))

private lemma row_1_7_1 : certified 6956920047 6173535744 [23, 37, 47] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase row_1_7_1_3 (capEnd (by decide)))))

private lemma row_1_7_2_1_1 : certified 100645762319949 96027290652672 [47] := branch (takeCase (fun _ => quick 853994527790753 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_1_7_2_1_2 : certified 3723893205838113 3555536788113408 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2_1 : certified 2720155738377 2527033964544 [37, 47] := branch (takeCase row_1_7_2_1_1 (takeCase row_1_7_2_1_2 (capEnd (by decide))))

private lemma row_1_7_2_2_1 : certified 2314852533358827 2212628822121984 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2_2 : certified 62563581982671 58227074266368 [37, 47] := branch (takeCase row_1_7_2_2_1 (capEnd (by decide)))

private lemma row_1_7_2 : certified 118267640799 105293081856 [23, 37, 47] := branch (takeCase row_1_7_2_1 (takeCase row_1_7_2_2 (capEnd (by decide))))

private lemma row_1_7_3_1_1 : certified 1710977959439133 1632776733573120 [47] := branch (takeCase (fun _ => quick 8242601155116433 (by decide)) (capEnd (by decide)))

private lemma row_1_7_3_1 : certified 46242647552409 42967808778240 [37, 47] := branch (takeCase row_1_7_3_1_1 (capEnd (by decide)))

private lemma row_1_7_3 : certified 2010549893583 1790325365760 [23, 37, 47] := branch (takeCase row_1_7_3_1 (capEnd (by decide)))

private lemma row_1_7 : certified 409230591 342974208 [17, 23, 37, 47] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (capEnd (by decide)))))

private lemma row_1_8_1_1_1 : certified 65123728559967 61932910846464 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_1_8_1_1_2 : certified 2409577956718779 2293147514762496 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1_1 : certified 1760100771891 1629813443328 [37, 47] := branch (takeCase row_1_8_1_1_1 (takeCase row_1_8_1_1_2 (capEnd (by decide))))

private lemma row_1_8_1_2_1 : certified 1497845756879241 1427037487420608 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1_2 : certified 40482317753493 37553618090016 [37, 47] := branch (takeCase row_1_8_1_2_1 (capEnd (by decide)))

private lemma row_1_8_1 : certified 76526120517 67908893472 [23, 37, 47] := branch (takeCase row_1_8_1_1 (takeCase row_1_8_1_2 (capEnd (by decide))))

private lemma row_1_8_2_1_1 : certified 1107103385519439 1056300201659136 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_8_2_1 : certified 29921713122147 27797373727872 [37, 47] := branch (takeCase row_1_8_2_1_1 (capEnd (by decide)))

private lemma row_1_8_2 : certified 1300944048789 1158223905328 [23, 37, 47] := branch (takeCase row_1_8_2_1 (capEnd (by decide)))

private lemma row_1_8 : certified 4501536501 3772716304 [17, 23, 37, 47] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (capEnd (by decide))))

private lemma row_1_9_1_1_1 : certified 716361014159637 681262019573760 [47] := branch (takeCase (fun _ => quick 7866918331065337 (by decide)) (capEnd (by decide)))

private lemma row_1_9_1_1 : certified 19361108490801 17927947883520 [37, 47] := branch (takeCase row_1_9_1_1_1 (capEnd (by decide)))

private lemma row_1_9_1 : certified 841787325687 746997828480 [23, 37, 47] := branch (takeCase row_1_9_1_1 (capEnd (by decide)))

private lemma row_1_9 : certified 49516901511 41499879360 [17, 23, 37, 47] := branch (takeCase row_1_9_1 (capEnd (by decide)))

private lemma row_1_10_1_1_1 : certified 7879971155756007 7493882215574016 [47] := branch (takeCase (fun _ => quick 71670407836646027 (by decide)) (capEnd (by decide)))

private lemma row_1_10_1_1 : certified 212972193398811 197207426725632 [37, 47] := branch (takeCase row_1_10_1_1_1 (capEnd (by decide)))

private lemma row_1_10_1 : certified 9259660582557 8216976113568 [23, 37, 47] := branch (takeCase row_1_10_1_1 (capEnd (by decide)))

private lemma row_1_10 : certified 544685916621 456498672976 [17, 23, 37, 47] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1 : certified 21 16 [11, 17, 23, 37, 47] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_11_49 : safe 1099477533 1077940224 1 49 27 :=
  scan_sound 1099477533 1077940224 1 49 [(7,0),(3,0),(12898254851,1),(5,0),(3,0),(9430687469,1),(21656221195,1),(3,0),(5,0),(51,0),(3,0),(11359052009,0),(111,0),(3,0),(7,0),(23235016369,1),(3,0),(21,0),(5,0),(3,0),(29627361719,1),(7,0),(3,0),(5,0),(147,0),(3,0),(51,0)] (by decide)
private lemma b_2_1_1_1_1_11 : barrier 1099477533 1077940224 1 := block (n:=27) z_2_1_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_12_49 : safe 1099477533 1077940224 2 49 27 :=
  scan_sound 1099477533 1077940224 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(583209792247,0),(318270811111,0),(3,0),(5,0),(147,0),(3,0),(1376127909199,0),(1858456771183,0),(3,0),(7,0),(147,0),(3,0),(841135712839,0),(5,0),(3,0),(1295887849615,0),(7,0),(3,0),(5,0),(2413615529311,0),(3,0),(2907477678391,0)] (by decide)
private lemma b_2_1_1_1_1_12 : barrier 1099477533 1077940224 2 := block (n:=27) z_2_1_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_13_49 : safe 1099477533 1077940224 3 49 27 :=
  scan_sound 1099477533 1077940224 3 49 [(7,0),(3,0),(37360358991323,0),(5,0),(3,0),(40418989402229,0),(9380187380467,0),(3,0),(5,0),(51,0),(3,0),(45540008265401,0),(111,0),(3,0),(7,0),(69547161714769,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(147,0),(3,0),(51,0)] (by decide)
private lemma b_2_1_1_1_1_13 : barrier 1099477533 1077940224 3 := block (n:=27) z_2_1_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_14_49 : safe 1099477533 1077940224 4 49 27 :=
  scan_sound 1099477533 1077940224 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(3726368898693871,0),(3,0),(5,0),(658788110557423,0),(3,0),(33,0),(6794941065313087,0),(3,0),(7,0),(13764812436585823,0),(3,0),(15009779460292015,0),(5,0),(3,0),(9198899038105471,0),(7,0),(3,0),(5,0),(33,0),(3,0),(17031926121652111,0)] (by decide)
private lemma b_2_1_1_1_1_14 : barrier 1099477533 1077940224 4 := block (n:=27) z_2_1_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_15_49 : safe 1099477533 1077940224 5 49 25 :=
  scan_sound 1099477533 1077940224 5 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(2499,0),(3,0),(245120882087595401,0),(777,0),(3,0),(7,0),(147,0),(3,0),(21,0),(5,0),(3,0),(21,0),(7,0),(3,0),(5,0),(147,0)] (by decide)
private lemma b_2_1_1_1_1_15 : barrier 1099477533 1077940224 5 := block (n:=25) z_2_1_1_1_1_15_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_16_49 : safe 1099477533 1077940224 6 49 2 :=
  scan_sound 1099477533 1077940224 6 49 [(7,0),(3,0)] (by decide)
private lemma b_2_1_1_1_1_16 : barrier 1099477533 1077940224 6 := block (n:=2) z_2_1_1_1_1_16_49 (by decide)
private lemma row_2_1_1_1_1_1 : certified 1099477533 1077940224 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_1_1_1_1_11
  · exact b_2_1_1_1_1_12
  · exact b_2_1_1_1_1_13
  · exact b_2_1_1_1_1_14
  · exact b_2_1_1_1_1_15
  · exact b_2_1_1_1_1_16

private lemma row_2_1_1_1_1 : certified 23393139 22457088 [47] := branch (takeCase row_2_1_1_1_1_1 (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 9722572378349393 (by decide)) (capEnd (by decide))))))))

private lemma row_2_1_1_1_2 : certified 865546143 831503232 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_1_3 : certified 32025207291 30766210560 [47] := branch (takeCase (fun _ => quick 165457010359 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_1_4 : certified 1184932669767 1138350381696 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (takeCase (fun _ => quick 561 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_1_5 : certified 43842508781379 42118964713728 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_1_6 : certified 1622172824911023 1558401694998912 [47] := branch (takeCase (fun _ => quick 7565708524582819 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_1 : certified 632247 590976 [37, 47] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase row_2_1_1_1_3 (takeCase row_2_1_1_1_4 (takeCase row_2_1_1_1_5 (takeCase row_2_1_1_1_6 (capEnd (by decide))))))))

private lemma row_2_1_1_2_1 : certified 538042197 517448736 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2_2 : certified 19907561289 19159220304 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_2_3 : certified 736579767693 708904768320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_2_4 : certified 27253451404641 26229490044912 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 8547 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_2_5 : certified 1008377701971717 970491145278816 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_2 : certified 14541681 13617072 [37, 47] := branch (takeCase row_2_1_1_2_1 (takeCase row_2_1_1_2_2 (takeCase row_2_1_1_2_3 (takeCase row_2_1_1_2_4 (takeCase row_2_1_1_2_5 (capEnd (by decide)))))))

private lemma row_2_1_1_3_1 : certified 12374970531 11902256640 [47] := branch (takeCase (fun _ => quick 173753190319 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3_2 : certified 457873909647 440696712960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3_3 : certified 16941334656939 16306091596800 [47] := branch (takeCase (fun _ => quick 250673858309191 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_3_4 : certified 626829382306743 603325702298880 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_3 : certified 334458663 313217280 [37, 47] := branch (takeCase row_2_1_1_3_1 (takeCase row_2_1_1_3_2 (takeCase row_2_1_1_3_3 (takeCase row_2_1_1_3_4 (capEnd (by decide))))))

private lemma row_2_1_1_4_1 : certified 284624322213 273752838432 [47] := branch (takeCase (fun _ => quick 2401520425001 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4_2 : certified 10531099921881 10136059044048 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4_3 : certified 389650697109597 375041388651840 [47] := branch (takeCase (fun _ => quick 2305063842926417 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_4 : certified 7692549249 7204022064 [37, 47] := branch (takeCase row_2_1_1_4_1 (takeCase row_2_1_1_4_2 (takeCase row_2_1_1_4_3 (capEnd (by decide)))))

private lemma row_2_1_1_5_1 : certified 6546359410899 6296316219648 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5_2 : certified 242215298203263 233129392659072 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_5 : certified 176928632727 165692532096 [37, 47] := branch (takeCase row_2_1_1_5_1 (takeCase row_2_1_1_5_2 (capEnd (by decide))))

private lemma row_2_1_1_6_1 : certified 150566266450677 144815273987616 [47] := branch (takeCase (fun _ => quick 1902979996948121 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6_2 : certified 5570951858675049 5361976065804624 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 4069358552721 3810928262832 [37, 47] := branch (takeCase row_2_1_1_6_1 (takeCase row_2_1_1_6_2 (capEnd (by decide))))

private lemma row_2_1_1_7_1 : certified 3463024128365571 3330751302650880 [47] := branch (takeCase (fun _ => quick 36084596668867279 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_7 : certified 93595246712583 87651350069760 [37, 47] := branch (takeCase row_2_1_1_7_1 (capEnd (by decide)))

private lemma row_2_1_1 : certified 27489 24624 [23, 37, 47] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase row_2_1_1_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_1_11_49 : safe 18691118061 18384869376 1 49 37 :=
  scan_sound 18691118061 18384869376 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(183934271579,0),(3,0),(5,0),(51,0),(3,0),(103304997721,0),(111,0),(3,0),(7,0),(485054278817,0),(3,0),(21,0),(5,0),(3,0),(270805120327,0),(7,0),(3,0),(5,0),(147,0),(3,0),(51,0),(66926388089,0),(3,0),(208754282701,0),(33,0),(3,0),(513304025119,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_2_1_2_1_1_11 : barrier 18691118061 18384869376 1 := block (n:=37) z_2_1_2_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_1_12_49 : safe 18691118061 18384869376 2 49 37 :=
  scan_sound 18691118061 18384869376 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(147,0),(3,0),(30070038335327,0),(18945688795775,0),(3,0),(7,0),(147,0),(3,0),(19667647773911,0),(5,0),(3,0),(30902086456991,0),(7,0),(3,0),(5,0),(24656747591279,0),(3,0),(32315570762951,0),(55271635906847,0),(3,0),(21,0),(21,0),(3,0),(18083756657039,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_2_1_2_1_1_12 : barrier 18691118061 18384869376 2 := block (n:=37) z_2_1_2_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_1_13_49 : safe 18691118061 18384869376 3 49 37 :=
  scan_sound 18691118061 18384869376 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(51,0),(3,0),(1363766975218729,0),(111,0),(3,0),(7,0),(107877066980417,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(147,0),(3,0),(51,0),(3177119567058569,0),(3,0),(5696517170004661,0),(33,0),(3,0),(3360943657740799,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_2_1_2_1_1_13 : barrier 18691118061 18384869376 3 := block (n:=37) z_2_1_2_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_1_14_49 : safe 18691118061 18384869376 4 49 37 :=
  scan_sound 18691118061 18384869376 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(124512992238510335,0),(3,0),(33,0),(65887957912964687,0),(3,0),(7,0),(238444590759822959,0),(3,0),(181045062538957247,0),(5,0),(3,0),(98597354238125711,0),(7,0),(3,0),(5,0),(33,0),(3,0),(488110696790453663,0),(33,0),(3,0),(395539827995636063,0),(631444416214345919,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_2_1_2_1_1_14 : barrier 18691118061 18384869376 4 := block (n:=37) z_2_1_2_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_1_15_49 : safe 18691118061 18384869376 5 49 7 :=
  scan_sound 18691118061 18384869376 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_2_1_2_1_1_15 : barrier 18691118061 18384869376 5 := block (n:=7) z_2_1_2_1_1_15_49 (by decide)
private lemma b_2_1_2_1_1_16 : barrier 18691118061 18384869376 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1_1 : certified 18691118061 18384869376 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_1_2_1_1_11
  · exact b_2_1_2_1_1_12
  · exact b_2_1_2_1_1_13
  · exact b_2_1_2_1_1_14
  · exact b_2_1_2_1_1_15
  · exact b_2_1_2_1_1_16

private lemma row_2_1_2_1_1 : certified 397683363 383018112 [47] := branch (takeCase row_2_1_2_1_1_1 (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_2_1_2 : certified 14714284431 14181749568 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_1_3 : certified 544428523947 524734813440 [47] := branch (takeCase (fun _ => quick 6024627472967 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_1_4 : certified 20143855386039 19415198176704 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_1_5 : certified 745322649283443 718362342617472 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_1 : certified 10748199 10079424 [37, 47] := branch (takeCase row_2_1_2_1_1 (takeCase row_2_1_2_1_2 (takeCase row_2_1_2_1_3 (takeCase row_2_1_2_1_4 (takeCase row_2_1_2_1_5 (capEnd (by decide)))))))

private lemma row_2_1_2_2_1 : certified 9146717349 8825375664 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2_2 : certified 338428541913 326771146296 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2_3 : certified 12521856050781 12090764659680 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_2_4 : certified 463308673878897 447358524654888 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_2 : certified 247208577 232246728 [37, 47] := branch (takeCase row_2_1_2_2_1 (takeCase row_2_1_2_2_2 (takeCase row_2_1_2_2_3 (takeCase row_2_1_2_2_4 (capEnd (by decide))))))

private lemma row_2_1_2_3_1 : certified 210374499027 202999599360 [47] := branch (takeCase (fun _ => quick 2467219950527 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3_2 : certified 7783856463999 7516327271040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3_3 : certified 288002689167963 278109451123200 [47] := branch (takeCase (fun _ => quick 3386802632990423 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_3 : certified 5685797271 5342094720 [37, 47] := branch (takeCase row_2_1_2_3_1 (takeCase row_2_1_2_3_2 (takeCase row_2_1_2_3_3 (capEnd (by decide)))))

private lemma row_2_1_2_4_1 : certified 4838613477621 4669006744368 [47] := branch (takeCase (fun _ => quick 41751697349017 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4_2 : certified 179028698671977 172876118140152 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4_3 : certified 6624061850863149 6396539239784160 [47] := branch (takeCase (fun _ => quick 97695378058363201 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_4 : certified 130773337233 122868598536 [37, 47] := branch (takeCase row_2_1_2_4_1 (takeCase row_2_1_2_4_2 (takeCase row_2_1_2_4_3 (capEnd (by decide)))))

private lemma row_2_1_2_5_1 : certified 111288109985283 107387171079552 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5_2 : certified 4117660069455471 3976151308129728 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 3007786756359 2825978186304 [37, 47] := branch (takeCase row_2_1_2_5_1 (takeCase row_2_1_2_5_2 (capEnd (by decide))))

private lemma row_2_1_2_6_1 : certified 2559626529661509 2469904950788784 [47] := branch (takeCase (fun _ => quick 39236673108004105 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_6 : certified 69179095396257 64997498704968 [37, 47] := branch (takeCase row_2_1_2_6_1 (capEnd (by decide)))

private lemma row_2_1_2 : certified 467313 419976 [23, 37, 47] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase row_2_1_2_6 (capEnd (by decide))))))))

private lemma row_2_1_3_1_1 : certified 6760617171 6512555520 [47] := branch (takeCase (fun _ => quick 570100159 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_1_2 : certified 250142835327 241135937280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_1_3 : certified 9255284907099 8922201062400 [47] := branch (takeCase (fun _ => quick 22642800168151 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_1_4 : certified 342445541562663 330121610691840 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_1 : certified 182719383 171383040 [37, 47] := branch (takeCase row_2_1_3_1_1 (takeCase row_2_1_3_1_2 (takeCase row_2_1_3_1_3 (takeCase row_2_1_3_1_4 (capEnd (by decide))))))

private lemma row_2_1_3_2_1 : certified 155494194933 150060133440 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2_2 : certified 5753285212521 5556173888160 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2_3 : certified 212871552863277 205582382812800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_2_4 : certified 7876247455941249 7606552113024480 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_2 : certified 4202545809 3948950880 [37, 47] := branch (takeCase row_2_1_3_2_1 (takeCase row_2_1_3_2_2 (takeCase row_2_1_3_2_3 (takeCase row_2_1_3_2_4 (capEnd (by decide))))))

private lemma row_2_1_3_3_1 : certified 3576366483459 3451654425600 [47] := branch (takeCase (fun _ => quick 16694401621711 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3_2 : certified 132325559887983 127802046758400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3_3 : certified 4896045715855371 4728766563072000 [47] := branch (takeCase (fun _ => quick 34986405030230119 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_3 : certified 96658553607 90833011200 [37, 47] := branch (takeCase row_2_1_3_3_1 (takeCase row_2_1_3_3_2 (takeCase row_2_1_3_3_3 (capEnd (by decide)))))

private lemma row_2_1_3_4_1 : certified 82256429119557 79388323145280 [47] := branch (takeCase (fun _ => quick 355049638097417 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4_2 : certified 3043487877423609 2939457122773920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 2223146732961 2089166398560 [37, 47] := branch (takeCase row_2_1_3_4_1 (takeCase row_2_1_3_4_2 (capEnd (by decide))))

private lemma row_2_1_3_5_1 : certified 1891897869749811 1825931703697920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_5 : certified 51132374858103 48050834307840 [37, 47] := branch (takeCase row_2_1_3_5_1 (capEnd (by decide)))

private lemma row_2_1_3 : certified 7944321 7140960 [23, 37, 47] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase row_2_1_3_5 (capEnd (by decide)))))))

private lemma row_2_1_4_1_1 : certified 114930491907 110714691456 [47] := branch (takeCase (fun _ => quick 505444244687 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_1_2 : certified 4252428200559 4099357128384 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_1_3 : certified 157339843420683 151679127294720 [47] := branch (takeCase (fun _ => quick 1354546499929703 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_1_4 : certified 5821574206565271 5612130623449152 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_1 : certified 3106229511 2913544512 [37, 47] := branch (takeCase row_2_1_4_1_1 (takeCase row_2_1_4_1_2 (takeCase row_2_1_4_1_3 (takeCase row_2_1_4_1_4 (capEnd (by decide))))))

private lemma row_2_1_4_2_1 : certified 2643401313861 2551051015632 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2_2 : certified 97805848612857 94456020499848 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2_3 : certified 3618816398675709 3494939891415840 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_2 : certified 71443278753 67132921464 [37, 47] := branch (takeCase row_2_1_4_2_1 (takeCase row_2_1_4_2_2 (takeCase row_2_1_4_2_3 (capEnd (by decide)))))

private lemma row_2_1_4_3_1 : certified 60798230218803 58678786471680 [47] := branch (takeCase (fun _ => quick 242074756464863 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3_2 : certified 2249534518095711 2172659278043520 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_3 : certified 1643195411319 1544178591360 [37, 47] := branch (takeCase row_2_1_4_3_1 (takeCase row_2_1_4_3_2 (capEnd (by decide))))

private lemma row_2_1_4_4_1 : certified 1398359295032469 1349616701960784 [47] := branch (takeCase (fun _ => quick 21562879025170297 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_4 : certified 37793494460337 35516228998968 [37, 47] := branch (takeCase row_2_1_4_4_1 (capEnd (by decide)))

private lemma row_2_1_4 : certified 135053457 121397688 [23, 37, 47] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase row_2_1_4_4 (capEnd (by decide))))))

private lemma row_2_1_5_1_1 : certified 1953818362419 1882151002368 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_5_1_2 : certified 72291279409503 69689117377152 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_1_3 : certified 2674777338151611 2578546873244160 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_1 : certified 52805901687 49530289536 [37, 47] := branch (takeCase row_2_1_5_1_1 (takeCase row_2_1_5_1_2 (takeCase row_2_1_5_1_3 (capEnd (by decide)))))

private lemma row_2_1_5_2_1 : certified 44937822335637 43367896012896 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2_2 : certified 1662699426418569 1605753412898544 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_2 : certified 1214535738801 1141260421392 [37, 47] := branch (takeCase row_2_1_5_2_1 (takeCase row_2_1_5_2_2 (capEnd (by decide))))

private lemma row_2_1_5_3_1 : certified 1033569913719651 997540031255040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_3 : certified 27934321992423 26251053454080 [37, 47] := branch (takeCase row_2_1_5_3_1 (capEnd (by decide)))

private lemma row_2_1_5 : certified 2295908769 2063762064 [23, 37, 47] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase row_2_1_5_3 (capEnd (by decide)))))

private lemma row_2_1_6_1_1 : certified 33214912161123 31996568287872 [47] := branch (takeCase (fun _ => quick 263349688625135 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_1_6_1_2 : certified 1228951749961551 1184715041606208 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_1 : certified 897700328679 842014954944 [37, 47] := branch (takeCase row_2_1_6_1_1 (takeCase row_2_1_6_1_2 (capEnd (by decide))))

private lemma row_2_1_6_2_1 : certified 763942979705829 737254260966384 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_2 : certified 20647107559617 19401427920168 [37, 47] := branch (takeCase row_2_1_6_2_1 (capEnd (by decide)))

private lemma row_2_1_6 : certified 39030449073 35083956456 [23, 37, 47] := branch (takeCase row_2_1_6_1 (takeCase row_2_1_6_2 (capEnd (by decide))))

private lemma row_2_1_7_1_1 : certified 564653506739091 543941662141440 [47] := branch (takeCase (fun _ => quick 759183023452159 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7_1 : certified 15260905587543 14314254266880 [37, 47] := branch (takeCase row_2_1_7_1_1 (capEnd (by decide)))

private lemma row_2_1_7 : certified 663517634241 596427261120 [23, 37, 47] := branch (takeCase row_2_1_7_1 (capEnd (by decide)))

private lemma row_2_1 : certified 1617 1368 [17, 23, 37, 47] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (capEnd (by decide)))))))))

private lemma row_2_2_1_1_1 : certified 257324529 248899392 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_1_2 : certified 9521007573 9215827488 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_1_3 : certified 352277280201 340992167040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_1_4 : certified 13034259367437 12616716730464 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 8547 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_1_5 : certified 482267596595169 466818525577152 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_1 : certified 6954717 6549984 [37, 47] := branch (takeCase row_2_2_1_1_1 (takeCase row_2_2_1_1_2 (takeCase row_2_2_1_1_3 (takeCase row_2_2_1_1_4 (takeCase row_2_2_1_1_5 (capEnd (by decide)))))))

private lemma row_2_2_1_2_1 : certified 5918464167 5735056824 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2_2 : certified 218983174179 212348025036 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2_3 : certified 8102377444623 7857027848880 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_2_4 : certified 299787965451051 290710181331108 [47] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_2 : certified 159958491 150922548 [37, 47] := branch (takeCase row_2_2_1_2_1 (takeCase row_2_2_1_2_2 (takeCase row_2_2_1_2_3 (takeCase row_2_2_1_2_4 (capEnd (by decide))))))

private lemma row_2_2_1_3_1 : certified 136124675841 131916677760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3_2 : certified 5036613006117 4884388568640 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3_3 : certified 186354681226329 180725848531200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3_4 : certified 6895123205374173 6686859867145920 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_3 : certified 3679045293 3471491520 [37, 47] := branch (takeCase row_2_2_1_3_1 (takeCase row_2_2_1_3_2 (takeCase row_2_2_1_3_3 (takeCase row_2_2_1_3_4 (capEnd (by decide))))))

private lemma row_2_2_1_4_1 : certified 3130867544343 3034093959288 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4_2 : certified 115842099140691 112341321071532 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4_3 : certified 4286157668205567 4156708724224560 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_4 : certified 84618041739 79844577876 [37, 47] := branch (takeCase row_2_2_1_4_1 (takeCase row_2_2_1_4_2 (takeCase row_2_2_1_4_3 (capEnd (by decide)))))

private lemma row_2_2_1_5_1 : certified 72009953519889 69784171434432 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5_2 : certified 2664368280235893 2583850768638048 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 1946214959997 1836425564064 [37, 47] := branch (takeCase row_2_2_1_5_1 (takeCase row_2_2_1_5_2 (capEnd (by decide))))

private lemma row_2_2_1_6_1 : certified 1656228930957447 1605035953362744 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_6 : certified 44762944079931 42237788246388 [37, 47] := branch (takeCase row_2_2_1_6_1 (capEnd (by decide)))

private lemma row_2_2_1 : certified 302379 272916 [23, 37, 47] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase row_2_2_1_6 (capEnd (by decide))))))))

private lemma row_2_2_2_1_1 : certified 4374516993 4245117408 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_1_2 : certified 161857128741 157181057712 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_1_3 : certified 5988713763417 5815810848960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_1_4 : certified 221582409246429 215185113125136 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_1_5 : certified 8198549142117873 7961849297343648 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_1 : certified 118230189 111713616 [37, 47] := branch (takeCase row_2_2_2_1_1 (takeCase row_2_2_2_1_2 (takeCase row_2_2_2_1_3 (takeCase row_2_2_2_1_4 (takeCase row_2_2_2_1_5 (capEnd (by decide)))))))

private lemma row_2_2_2_2_1 : certified 100613890839 97814580276 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2_2 : certified 3722713961043 3621713538114 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2_3 : certified 137740416558591 134005974978120 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2_4 : certified 5096395412667867 4958223648258342 [47] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_2 : certified 2719294347 2574067902 [37, 47] := branch (takeCase row_2_2_2_2_1 (takeCase row_2_2_2_2_2 (takeCase row_2_2_2_2_3 (takeCase row_2_2_2_2_4 (capEnd (by decide))))))

private lemma row_2_2_2_3_1 : certified 2314119489297 2249912226240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3_2 : certified 85622421103989 83305960587360 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3_3 : certified 3168029580847593 3082379749948800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 62543769981 59208216480 [37, 47] := branch (takeCase row_2_2_2_3_1 (takeCase row_2_2_2_3_2 (takeCase row_2_2_2_3_3 (capEnd (by decide)))))

private lemma row_2_2_2_4_1 : certified 53224748253831 51748158083412 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4_2 : certified 1969315685391747 1916043642720018 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 1438506709563 1361793633774 [37, 47] := branch (takeCase row_2_2_2_4_1 (takeCase row_2_2_2_4_2 (capEnd (by decide))))

private lemma row_2_2_2_5_1 : certified 1224169209838113 1190207812798368 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_5 : certified 33085654319949 31321258231536 [37, 47] := branch (takeCase row_2_2_2_5_1 (capEnd (by decide)))

private lemma row_2_2_2 : certified 5140443 4654734 [23, 37, 47] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase row_2_2_2_5 (capEnd (by decide)))))))

private lemma row_2_2_3_1_1 : certified 74366788881 72180823680 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_3_1_2 : certified 2751571188597 2672589971520 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_1_3 : certified 101808133978089 98887728441600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_1_4 : certified 3766900957189293 3658847851834560 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_1 : certified 2009913213 1899495360 [37, 47] := branch (takeCase row_2_2_3_1_1 (takeCase row_2_2_3_1_2 (takeCase row_2_2_3_1_3 (takeCase row_2_2_3_1_4 (capEnd (by decide))))))

private lemma row_2_2_3_2_1 : certified 1710436144263 1663166478960 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2_2 : certified 63286137337731 61580927260440 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2_3 : certified 2341587081496047 2278538076175200 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_2 : certified 46228003899 43767538920 [37, 47] := branch (takeCase row_2_2_3_2_1 (takeCase row_2_2_3_2_2 (takeCase row_2_2_3_2_3 (capEnd (by decide)))))

private lemma row_2_2_3_3_1 : certified 39340031318049 38255836550400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3_2 : certified 1455581158767813 1416472684905600 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_3 : certified 1063244089677 1006732540800 [37, 47] := branch (takeCase row_2_2_3_3_1 (takeCase row_2_2_3_3_2 (capEnd (by decide))))

private lemma row_2_2_3_4_1 : certified 904820720315127 879887248193520 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_4 : certified 24454614062571 23154927584040 [37, 47] := branch (takeCase row_2_2_3_4_1 (capEnd (by decide)))

private lemma row_2_2_3 : certified 87387531 79145640 [23, 37, 47] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase row_2_2_3_4 (capEnd (by decide))))))

private lemma row_2_2_4_1_1 : certified 1264235410977 1227087830304 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_4_1_2 : certified 46776710206149 45434541506256 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_1_3 : certified 1730738277627513 1681110327516480 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_1 : certified 34168524621 32291785008 [37, 47] := branch (takeCase row_2_2_4_1_1 (takeCase row_2_2_4_1_2 (takeCase row_2_2_4_1_3 (capEnd (by decide)))))

private lemma row_2_2_4_2_1 : certified 29077414452471 28274148756588 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2_2 : certified 1075864334741427 1046887560539982 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_2 : certified 785876066283 744056546226 [37, 47] := branch (takeCase row_2_2_4_2_1 (takeCase row_2_2_4_2_2 (capEnd (by decide))))

private lemma row_2_2_4_3_1 : certified 668780532406833 650356550061120 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_3 : certified 18075149524509 17114646054240 [37, 47] := branch (takeCase row_2_2_4_3_1 (capEnd (by decide)))

private lemma row_2_2_4 : certified 1485588027 1345491042 [23, 37, 47] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase row_2_2_4_3 (capEnd (by decide)))))

private lemma row_2_2_5_1_1 : certified 21492001986609 20860506942912 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_2_5_1_2 : certified 795204073504533 772387717596768 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_1 : certified 580864918557 548960709024 [37, 47] := branch (takeCase row_2_2_5_1_1 (takeCase row_2_2_5_1_2 (capEnd (by decide))))

private lemma row_2_2_5_2_1 : certified 494316045692007 480660847476264 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_2 : certified 13359893126811 12648969670428 [37, 47] := branch (takeCase row_2_2_5_2_1 (capEnd (by decide)))

private lemma row_2_2_5 : certified 25254996459 22873362876 [23, 37, 47] := branch (takeCase row_2_2_5_1 (takeCase row_2_2_5_2 (capEnd (by decide))))

private lemma row_2_2_6_1_1 : certified 365364033772353 354628631857248 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6_1 : certified 9874703615469 9332332417296 [37, 47] := branch (takeCase row_2_2_6_1_1 (capEnd (by decide)))

private lemma row_2_2_6_2_1 : certified 8403372776764119 8171234725710756 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6_2 : certified 227118183155787 215032492781862 [37, 47] := branch (takeCase row_2_2_6_2_1 (capEnd (by decide)))

private lemma row_2_2_6 : certified 429334939803 388847184054 [23, 37, 47] := branch (takeCase row_2_2_6_1 (takeCase row_2_2_6_2 (capEnd (by decide))))

private lemma row_2_2_7_1_1 : certified 6211188574130001 6028686755400960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_2_7_1 : certified 167869961462973 158649651457920 [37, 47] := branch (takeCase row_2_2_7_1_1 (capEnd (by decide)))

private lemma row_2_2_7 : certified 7298693976651 6610402144080 [23, 37, 47] := branch (takeCase row_2_2_7_1 (capEnd (by decide)))

private lemma row_2_2 : certified 17787 15162 [17, 23, 37, 47] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (capEnd (by decide)))))))))

private lemma row_2_3_1_1_1 : certified 2830569819 2739764736 [47] := branch (takeCase (fun _ => quick 10959172567 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_1_2 : certified 104731083303 101443394304 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_1_3 : certified 3875050082211 3753477688320 [47] := branch (takeCase (fun _ => quick 44609830063279 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_1_4 : certified 143376853041807 138878746566912 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_1_5 : certified 5304943562546859 5138513695074816 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_1 : certified 76501887 72099072 [37, 47] := branch (takeCase row_2_3_1_1_1 (takeCase row_2_3_1_1_2 (takeCase row_2_3_1_1_3 (takeCase row_2_3_1_1_4 (takeCase row_2_3_1_1_5 (capEnd (by decide)))))))

private lemma row_2_3_1_2_1 : certified 65103105837 63128745792 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2_2 : certified 2408814915969 2337424877088 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2_3 : certified 89126151890853 86486381735040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2_4 : certified 3297667619961561 3199997785479264 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_2 : certified 1759543401 1661282784 [37, 47] := branch (takeCase row_2_3_1_2_1 (takeCase row_2_3_1_2_2 (takeCase row_2_3_1_2_3 (takeCase row_2_3_1_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_3_1 : certified 1497371434251 1452075310080 [47] := branch (takeCase (fun _ => quick 14216468303719 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3_2 : certified 55402743067287 53764998981120 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3_3 : certified 2049901493489619 1989343174809600 [47] := branch (takeCase (fun _ => quick 14297527854932671 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 40469498223 38212508160 [37, 47] := branch (takeCase row_2_3_1_3_1 (takeCase row_2_3_1_3_2 (takeCase row_2_3_1_3_3 (capEnd (by decide)))))

private lemma row_2_3_1_4_1 : certified 34439542987773 33397846288704 [47] := branch (takeCase (fun _ => quick 436938427094321 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4_2 : certified 1274263090547601 1236599203373856 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_4 : certified 930798459129 878890691808 [37, 47] := branch (takeCase row_2_3_1_4_1 (takeCase row_2_3_1_4_2 (capEnd (by decide))))

private lemma row_2_3_1_5_1 : certified 792109488718779 768150578797056 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_5 : certified 21408364559967 20214488915712 [37, 47] := branch (takeCase row_2_3_1_5_1 (capEnd (by decide)))

private lemma row_2_3_1 : certified 3326169 3004128 [23, 37, 47] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase row_2_3_1_5 (capEnd (by decide)))))))

private lemma row_2_3_2_1_1 : certified 48119686923 46728209664 [47] := branch (takeCase (fun _ => quick 318815505767 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_2_1_2 : certified 1780428416151 1730173447296 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_1_3 : certified 65875851397587 64017647239680 [47] := branch (takeCase (fun _ => quick 332341363409087 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_1_4 : certified 2437406501710719 2368654177557888 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_1 : certified 1300532079 1229689728 [37, 47] := branch (takeCase row_2_3_2_1_1 (takeCase row_2_3_2_1_2 (takeCase row_2_3_2_1_3 (takeCase row_2_3_2_1_4 (capEnd (by decide))))))

private lemma row_2_3_2_2_1 : certified 1106752799229 1076695831008 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2_2 : certified 40949853571473 39866079848112 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2_3 : certified 1515144582144501 1475073288480960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_2 : certified 29912237817 28334100816 [37, 47] := branch (takeCase row_2_3_2_2_1 (takeCase row_2_3_2_2_2 (takeCase row_2_3_2_2_3 (capEnd (by decide)))))

private lemma row_2_3_2_3_1 : certified 25455314382267 24765951121920 [47] := branch (takeCase (fun _ => quick 245847872024567 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3_2 : certified 941846632143879 916991927066880 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_3 : certified 687981469791 651735555840 [37, 47] := branch (takeCase row_2_3_2_3_1 (takeCase row_2_3_2_3_2 (capEnd (by decide))))

private lemma row_2_3_2_4_1 : certified 585472230792141 569618822812896 [47] := branch (takeCase (fun _ => quick 2103790473936673 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_4 : certified 15823573805193 14989969021392 [37, 47] := branch (takeCase row_2_3_2_4_1 (capEnd (by decide)))

private lemma row_2_3_2 : certified 56544873 51237072 [23, 37, 47] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase row_2_3_2_4 (capEnd (by decide))))))

private lemma row_2_3_3_1_1 : certified 818034677691 794531773440 [47] := branch (takeCase (fun _ => quick 1352893930999 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_3_1_2 : certified 30267283074567 29418584348160 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_1_3 : certified 1119889473758979 1088508529612800 [47] := branch (takeCase (fun _ => quick 16447711760122831 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_1 : certified 22109045343 20908730880 [37, 47] := branch (takeCase row_2_3_3_1_1 (takeCase row_2_3_3_1_2 (takeCase row_2_3_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_3_2_1 : certified 18814797586893 18307336279680 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2_2 : certified 696147510715041 677853214355520 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_2 : certified 508508042889 481772007360 [37, 47] := branch (takeCase row_2_3_3_2_1 (takeCase row_2_3_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_3_1 : certified 432740344498539 421101839923200 [47] := branch (takeCase (fun _ => quick 4157185045747591 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_3 : certified 11695684986447 11081627366400 [37, 47] := branch (takeCase row_2_3_3_3_1 (capEnd (by decide)))

private lemma row_2_3_3 : certified 961262841 871197120 [23, 37, 47] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase row_2_3_3_3 (capEnd (by decide)))))

private lemma row_2_3_4_1_1 : certified 13906589520747 13507192357632 [47] := branch (takeCase (fun _ => quick 57802736149895 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_3_4_1_2 : certified 514543812267639 500121569662848 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_1 : certified 375853770831 355452430464 [37, 47] := branch (takeCase row_2_3_4_1_1 (takeCase row_2_3_4_1_2 (capEnd (by decide))))

private lemma row_2_3_4_2_1 : certified 319851558977181 311228223907104 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_2 : certified 8644636729113 8190216418608 [37, 47] := branch (takeCase row_2_3_4_2_1 (capEnd (by decide)))

private lemma row_2_3_4_3_1 : certified 7356585856475163 7158811949544960 [47] := branch (takeCase (fun _ => quick 54758522420221463 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_3 : certified 198826644769599 188389788145920 [37, 47] := branch (takeCase row_2_3_4_3_1 (capEnd (by decide)))

private lemma row_2_3_4 : certified 16341468297 14810517936 [23, 37, 47] := branch (takeCase row_2_3_4_1 (takeCase row_2_3_4_2 (takeCase row_2_3_4_3 (capEnd (by decide)))))

private lemma row_2_3_5_1_1 : certified 236412021852699 229622422288896 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5_1_2 : certified 8747244808549863 8502072320012544 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5_1 : certified 6389514104127 6042695323392 [37, 47] := branch (takeCase row_2_3_5_1_1 (takeCase row_2_3_5_1_2 (capEnd (by decide))))

private lemma row_2_3_5_2_1 : certified 5437476502612077 5290883313573312 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5_2 : certified 146958824394921 139233771409824 [37, 47] := branch (takeCase row_2_3_5_2_1 (capEnd (by decide)))

private lemma row_2_3_5 : certified 277804961049 251778971808 [23, 37, 47] := branch (takeCase row_2_3_5_1 (takeCase row_2_3_5_2 (capEnd (by decide))))

private lemma row_2_3_6_1_1 : certified 4019004371495883 3903581331120384 [47] := branch (takeCase (fun _ => quick 28269161267677607 (by decide)) (capEnd (by decide)))

private lemma row_2_3_6_1 : certified 108621739770159 102725824503168 [37, 47] := branch (takeCase row_2_3_6_1_1 (capEnd (by decide)))

private lemma row_2_3_6 : certified 4722684337833 4280242687632 [23, 37, 47] := branch (takeCase row_2_3_6_1 (capEnd (by decide)))

private lemma row_2_3 : certified 195657 166896 [17, 23, 37, 47] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (capEnd (by decide))))))))

private lemma row_2_4_1_1_1 : certified 31136268009 30139283520 [47] := branch (takeCase (fun _ => quick 455476030181 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_2_4_1_1_2 : certified 1152041916333 1115946629280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_1_3 : certified 42625550904321 41290818422400 [47] := branch (takeCase (fun _ => quick 145341336463469 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_1_4 : certified 1577145383459877 1527761074767840 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_1 : certified 841520757 793139040 [37, 47] := branch (takeCase row_2_4_1_1_1 (takeCase row_2_4_1_1_2 (takeCase row_2_4_1_1_3 (takeCase row_2_4_1_1_4 (capEnd (by decide))))))

private lemma row_2_4_1_2_1 : certified 716134164207 694459324440 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2_2 : certified 26496964075659 25713270249660 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2_3 : certified 980387670799383 951409274482800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_2 : certified 19354977411 18275245380 [37, 47] := branch (takeCase row_2_4_1_2_1 (takeCase row_2_4_1_2_2 (takeCase row_2_4_1_2_3 (capEnd (by decide)))))

private lemma row_2_4_1_3_1 : certified 16471085776761 15973820265600 [47] := branch (takeCase (fun _ => quick 116728425941909 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3_2 : certified 609430173740157 591451713518400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_3 : certified 445164480453 420363691200 [37, 47] := branch (takeCase row_2_4_1_3_1 (takeCase row_2_4_1_3_2 (capEnd (by decide))))

private lemma row_2_4_1_4_1 : certified 378834972865503 367399121912280 [47] := branch (takeCase (fun _ => quick 2773998207611443 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_4 : certified 10238783050419 9668397945060 [37, 47] := branch (takeCase row_2_4_1_4_1 (capEnd (by decide)))

private lemma row_2_4_1_5_1 : certified 8713204375906569 8450181059785920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_5 : certified 235492010159637 222373185783840 [37, 47] := branch (takeCase row_2_4_1_5_1 (capEnd (by decide)))

private lemma row_2_4_1 : certified 36587859 33047460 [23, 37, 47] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase row_2_4_1_4 (takeCase row_2_4_1_5 (capEnd (by decide)))))))

private lemma row_2_4_2_1_1 : certified 529316556153 514042224480 [47] := branch (takeCase (fun _ => quick 2932771207573 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_2_1_2 : certified 19584712577661 19033089732720 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_1_3 : certified 724634365373457 704237847537600 [47] := branch (takeCase (fun _ => quick 759880460889757 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_1 : certified 14305852869 13527426960 [37, 47] := branch (takeCase row_2_4_2_1_1 (takeCase row_2_4_2_1_2 (takeCase row_2_4_2_1_3 (capEnd (by decide)))))

private lemma row_2_4_2_2_1 : certified 12174280791519 11844389589060 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2_2 : certified 450448389286203 438554109258090 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_2 : certified 329034615987 311694462870 [37, 47] := branch (takeCase row_2_4_2_2_1 (takeCase row_2_4_2_2_2 (capEnd (by decide))))

private lemma row_2_4_2_3_1 : certified 280008458204937 272442378974400 [47] := branch (takeCase (fun _ => quick 2399807296215877 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_3 : certified 7567796167701 7169536288800 [37, 47] := branch (takeCase row_2_4_2_3_1 (capEnd (by decide)))

private lemma row_2_4_2_4_1 : certified 6440194538713551 6266196134837220 [47] := branch (takeCase (fun _ => quick 26481440261614979 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_4 : certified 174059311857123 164899898285190 [37, 47] := branch (takeCase row_2_4_2_4_1 (capEnd (by decide)))

private lemma row_2_4_2 : certified 621993603 563642790 [23, 37, 47] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase row_2_4_2_3 (takeCase row_2_4_2_4 (capEnd (by decide))))))

private lemma row_2_4_3_1_1 : certified 8998381454601 8740392220800 [47] := branch (takeCase (fun _ => quick 41798609281349 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_1_2 : certified 332940113820237 323624522491200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_1 : certified 243199498773 230010321600 [37, 47] := branch (takeCase row_2_4_3_1_1 (takeCase row_2_4_3_1_2 (capEnd (by decide))))

private lemma row_2_4_3_2_1 : certified 206962773455823 201393204087600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_2_2 : certified 7657622617865451 7456848372401400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_2 : certified 5593588471779 5299821160200 [37, 47] := branch (takeCase row_2_4_3_2_1 (takeCase row_2_4_3_2_2 (capEnd (by decide))))

private lemma row_2_4_3_3_1 : certified 4760143789483929 4632407877024000 [47] := branch (takeCase (fun _ => quick 66985651915528181 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_3 : certified 128652534850917 121905470448000 [37, 47] := branch (takeCase row_2_4_3_3_1 (capEnd (by decide)))

private lemma row_2_4_3 : certified 10573891251 9583763400 [23, 37, 47] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (takeCase row_2_4_3_3 (capEnd (by decide)))))

private lemma row_2_4_4_1_1 : certified 152972484728217 148588342158240 [47] := branch (takeCase (fun _ => quick 414751532994037 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_4_4_1_2 : certified 5659981934944029 5501678879385360 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4_1 : certified 4134391479141 3910219530480 [37, 47] := branch (takeCase row_2_4_4_1_1 (takeCase row_2_4_4_1_2 (capEnd (by decide))))

private lemma row_2_4_4_2_1 : certified 3518367148748991 3423723050562780 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4_2 : certified 95091004020243 90097975014810 [37, 47] := branch (takeCase row_2_4_4_2_1 (capEnd (by decide)))

private lemma row_2_4_4 : certified 179756151267 162925813770 [23, 37, 47] := branch (takeCase row_2_4_4_1 (takeCase row_2_4_4_2 (capEnd (by decide))))

private lemma row_2_4_5_1_1 : certified 2600532240379689 2526003491094720 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_4_5_1 : certified 70284655145397 66473776081440 [37, 47] := branch (takeCase row_2_4_5_1_1 (capEnd (by decide)))

private lemma row_2_4_5 : certified 3055854571539 2769740670060 [23, 37, 47] := branch (takeCase row_2_4_5_1 (capEnd (by decide)))

private lemma row_2_4 : certified 2152227 1835970 [17, 23, 37, 47] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (capEnd (by decide)))))))

private lemma row_2_5_1_1_1 : certified 342498948099 331533990144 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 13209 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_1_1_2 : certified 12672461079663 12275482214016 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 201243 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_1_3 : certified 468881059947531 454201566497280 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_1 : certified 9256728327 8724578688 [37, 47] := branch (takeCase row_2_5_1_1_1 (takeCase row_2_5_1_1_2 (takeCase row_2_5_1_1_3 (capEnd (by decide)))))

private lemma row_2_5_1_2_1 : certified 7877475806277 7639095689568 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2_2 : certified 291466604832249 282847569347952 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_2 : certified 212904751521 201028833936 [37, 47] := branch (takeCase row_2_5_1_2_1 (takeCase row_2_5_1_2_2 (capEnd (by decide))))

private lemma row_2_5_1_3_1 : certified 181181943544371 175713014776320 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_3_2 : certified 6703731911141727 6506005573428480 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_3 : certified 4896809284983 4624026704640 [37, 47] := branch (takeCase row_2_5_1_3_1 (takeCase row_2_5_1_3_2 (capEnd (by decide))))

private lemma row_2_5_1_4_1 : certified 4167184701520533 4041413153771616 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_4 : certified 112626613554609 106352977730832 [37, 47] := branch (takeCase row_2_5_1_4_1 (capEnd (by decide)))

private lemma row_2_5_1 : certified 402466449 363524112 [23, 37, 47] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase row_2_5_1_3 (takeCase row_2_5_1_4 (capEnd (by decide))))))

private lemma row_2_5_2_1_1 : certified 5822482117683 5654496387456 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_1_2 : certified 215431838354271 209365168872384 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_1_3 : certified 7970978019108027 7746660050814720 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_1 : certified 157364381559 148802536512 [37, 47] := branch (takeCase row_2_5_2_1_1 (takeCase row_2_5_2_1_2 (takeCase row_2_5_2_1_3 (capEnd (by decide)))))

private lemma row_2_5_2_2_1 : certified 133917088706709 130289020927632 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_2_2 : certified 4954932282148233 4824122432767848 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_2 : certified 3619380775857 3428658445464 [37, 47] := branch (takeCase row_2_5_2_2_1 (takeCase row_2_5_2_2_2 (capEnd (by decide))))

private lemma row_2_5_2_3_1 : certified 3080093040254307 2996883085351680 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_3 : certified 83245757844711 78865344351360 [37, 47] := branch (takeCase row_2_5_2_3_1 (capEnd (by decide)))

private lemma row_2_5_2 : certified 6841929633 6200105688 [23, 37, 47] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase row_2_5_2_3 (capEnd (by decide)))))

private lemma row_2_5_3_1_1 : certified 98982196000611 96144857141760 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_5_3_1_2 : certified 3662341252022607 3559889842064640 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3_1 : certified 2675194486503 2530127819520 [37, 47] := branch (takeCase row_2_5_3_1_1 (takeCase row_2_5_3_1_2 (capEnd (by decide))))

private lemma row_2_5_3_2_1 : certified 2276590508014053 2215337749974720 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3_2 : certified 61529473189569 58298361841440 [37, 47] := branch (takeCase row_2_5_3_2_1 (capEnd (by decide)))

private lemma row_2_5_3 : certified 116312803761 105421992480 [23, 37, 47] := branch (takeCase row_2_5_3_1 (takeCase row_2_5_3_2 (capEnd (by decide))))

private lemma row_2_5_4_1_1 : certified 1682697332010387 1634480989964928 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_2_5_4_1 : certified 45478306270551 43012657630656 [37, 47] := branch (takeCase row_2_5_4_1_1 (capEnd (by decide)))

private lemma row_2_5_4 : certified 1977317663937 1792194067944 [23, 37, 47] := branch (takeCase row_2_5_4_1 (capEnd (by decide)))

private lemma row_2_5 : certified 23674497 20195784 [17, 23, 37, 47] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (capEnd (by decide))))))

private lemma row_2_6_1_1_1 : certified 3767488429089 3646875763008 [47] := branch (takeCase (fun _ => quick 4114087679693 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_2_6_1_1_2 : certified 139397071876293 135030373646112 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_1_3 : certified 5157691659422841 4996219795320960 [47] := branch (takeCase (fun _ => quick 69147367435829909 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_1 : certified 101824011597 95970414816 [37, 47] := branch (takeCase row_2_6_1_1_1 (takeCase row_2_6_1_1_2 (takeCase row_2_6_1_1_3 (capEnd (by decide)))))

private lemma row_2_6_1_2_1 : certified 86652233869047 84030095705976 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2_2 : certified 3206132653154739 3111324859429164 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_2 : certified 2341952266731 2211318308052 [37, 47] := branch (takeCase row_2_6_1_2_1 (takeCase row_2_6_1_2_2 (capEnd (by decide))))

private lemma row_2_6_1_3_1 : certified 1993001378988081 1932844154394240 [47] := branch (takeCase (fun _ => quick 18373753776311549 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_3 : certified 53864902134813 50864319852480 [37, 47] := branch (takeCase row_2_6_1_3_1 (capEnd (by decide)))

private lemma row_2_6_1 : certified 4427130939 3998767284 [23, 37, 47] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase row_2_6_1_3 (capEnd (by decide)))))

private lemma row_2_6_2_1_1 : certified 64047303294513 62199492180192 [47] := branch (takeCase (fun _ => quick 979225543316221 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_6_2_1_2 : certified 2369750221896981 2303018039408688 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2_1 : certified 1731008197149 1636828741584 [37, 47] := branch (takeCase row_2_6_2_1_1 (takeCase row_2_6_2_1_2 (capEnd (by decide))))

private lemma row_2_6_2_2_1 : certified 1473087975773799 1433179965651924 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2_2 : certified 39813188534427 37715262253998 [37, 47] := branch (takeCase row_2_6_2_2_1 (capEnd (by decide)))

private lemma row_2_6_2 : certified 75261225963 68201197566 [23, 37, 47] := branch (takeCase row_2_6_2_1 (takeCase row_2_6_2_2 (capEnd (by decide))))

private lemma row_2_6_3_1_1 : certified 1088804156006721 1057593971272320 [47] := branch (takeCase (fun _ => quick 14923887946241069 (by decide)) (capEnd (by decide)))

private lemma row_2_6_3_1 : certified 29427139351533 27831420296640 [37, 47] := branch (takeCase row_2_6_3_1_1 (capEnd (by decide)))

private lemma row_2_6_3 : certified 1279440841371 1159642512360 [23, 37, 47] := branch (takeCase row_2_6_3_1 (capEnd (by decide)))

private lemma row_2_6 : certified 260419467 222153738 [17, 23, 37, 47] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (capEnd (by decide)))))

private lemma row_2_7_1_1_1 : certified 41442372719979 40115635264512 [47] := branch (takeCase (fun _ => quick 335039272917895 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_2_7_1_1_2 : certified 1533367790639223 1485334179399168 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1_1 : certified 1120064127567 1055674612224 [37, 47] := branch (takeCase row_2_7_1_1_1 (takeCase row_2_7_1_1_2 (capEnd (by decide))))

private lemma row_2_7_1_2_1 : certified 953174572559517 924331095886464 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1_2 : certified 25761474934041 24324502523328 [37, 47] := branch (takeCase row_2_7_1_2_1 (capEnd (by decide)))

private lemma row_2_7_1 : certified 48698440329 43986442176 [23, 37, 47] := branch (takeCase row_2_7_1_1 (takeCase row_2_7_1_2 (capEnd (by decide))))

private lemma row_2_7_2_1_1 : certified 704520336239643 684194445900288 [47] := branch (takeCase (fun _ => quick 4649000063310359 (by decide)) (capEnd (by decide)))

private lemma row_2_7_2_1 : certified 19041090168639 18005116997376 [37, 47] := branch (takeCase row_2_7_2_1_1 (capEnd (by decide)))

private lemma row_2_7_2 : certified 827873485593 750213208224 [23, 37, 47] := branch (takeCase row_2_7_2_1 (capEnd (by decide)))

private lemma row_2_7 : certified 2864614137 2443691232 [17, 23, 37, 47] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (capEnd (by decide))))

private lemma row_2_8_1_1_1 : certified 455866099919769 441271989781056 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_8_1_1 : certified 12320705403237 11612420783712 [37, 47] := branch (takeCase row_2_8_1_1_1 (capEnd (by decide)))

private lemma row_2_8_1 : certified 535682843619 483850865988 [23, 37, 47] := branch (takeCase row_2_8_1_1 (capEnd (by decide)))

private lemma row_2_8_2_1_1 : certified 7749723698636073 7526138936821344 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_8_2_1 : certified 209451991855029 198056287811088 [37, 47] := branch (takeCase row_2_8_2_1_1 (capEnd (by decide)))

private lemma row_2_8_2 : certified 9106608341523 8252345325462 [23, 37, 47] := branch (takeCase row_2_8_2_1 (capEnd (by decide)))

private lemma row_2_8 : certified 31510755507 26880603666 [17, 23, 37, 47] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1_1_1 : certified 5014527099117459 4853991889463040 [47] := branch (takeCase (fun _ => quick 11440098915126271 (by decide)) (capEnd (by decide)))

private lemma row_2_9_1_1 : certified 135527759435607 127736628670080 [37, 47] := branch (takeCase row_2_9_1_1_1 (capEnd (by decide)))

private lemma row_2_9_1 : certified 5892511279809 5322359527920 [23, 37, 47] := branch (takeCase row_2_9_1_1 (capEnd (by decide)))

private lemma row_2_9 : certified 346618310577 295686640440 [17, 23, 37, 47] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2 : certified 147 114 [11, 17, 23, 37, 47] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_1_11_49 : safe 7696342731 7564492800 1 49 34 :=
  scan_sound 7696342731 7564492800 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(3616588907,0),(126596698333,0),(3,0),(5,0),(51,0),(3,0),(127020399503,0),(111,0),(3,0),(7,0),(105475962247,0),(3,0),(21,0),(5,0),(3,0),(155387256017,0),(7,0),(3,0),(5,0),(147,0),(3,0),(51,0),(66210703471,0),(3,0),(125853926459,0),(33,0),(3,0),(120644150201,0),(5,0)] (by decide)
private lemma b_3_1_1_1_1_11 : barrier 7696342731 7564492800 1 := block (n:=34) z_3_1_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_1_12_49 : safe 7696342731 7564492800 2 49 34 :=
  scan_sound 7696342731 7564492800 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(7946881513873,0),(5428090174753,0),(3,0),(5,0),(147,0),(3,0),(4184030172793,0),(2591245764697,0),(3,0),(7,0),(147,0),(3,0),(528325166017,0),(5,0),(3,0),(19547998679353,0),(7,0),(3,0),(5,0),(21200335802857,0),(3,0),(879264485713,0),(5116345283257,0),(3,0),(21,0),(21,0),(3,0),(18641696095177,0),(5,0)] (by decide)
private lemma b_3_1_1_1_1_12 : barrier 7696342731 7564492800 2 := block (n:=34) z_3_1_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_1_13_49 : safe 7696342731 7564492800 3 49 34 :=
  scan_sound 7696342731 7564492800 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(13299731037347,0),(496761512213173,0),(3,0),(5,0),(51,0),(3,0),(866294179992383,0),(111,0),(3,0),(7,0),(745180234856167,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(147,0),(3,0),(51,0),(1031003625521119,0),(3,0),(1837570912454291,0),(33,0),(3,0),(1060272650509529,0),(5,0)] (by decide)
private lemma b_3_1_1_1_1_13 : barrier 7696342731 7564492800 3 := block (n:=34) z_3_1_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_1_14_49 : safe 7696342731 7564492800 4 49 34 :=
  scan_sound 7696342731 7564492800 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(33,0),(9393193371538393,0),(3,0),(5,0),(21500172344929753,0),(3,0),(33,0),(61151438737456393,0),(3,0),(7,0),(80016137760170473,0),(3,0),(46657832994908953,0),(5,0),(3,0),(156744824822728393,0),(7,0),(3,0),(5,0),(33,0),(3,0),(48715573260960313,0),(33,0),(3,0),(78449942005742713,0),(210082224974558233,0),(3,0),(33,0),(5,0)] (by decide)
private lemma b_3_1_1_1_1_14 : barrier 7696342731 7564492800 4 := block (n:=34) z_3_1_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_1_15_49 : safe 7696342731 7564492800 5 49 12 :=
  scan_sound 7696342731 7564492800 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(2499,0),(3,0),(2193874266764116463,0)] (by decide)
private lemma b_3_1_1_1_1_15 : barrier 7696342731 7564492800 5 := block (n:=12) z_3_1_1_1_1_15_49 (by decide)
private lemma b_3_1_1_1_1_16 : barrier 7696342731 7564492800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1_1 : certified 7696342731 7564492800 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_3_1_1_1_1_11
  · exact b_3_1_1_1_1_12
  · exact b_3_1_1_1_1_13
  · exact b_3_1_1_1_1_14
  · exact b_3_1_1_1_1_15
  · exact b_3_1_1_1_1_16

private lemma row_3_1_1_1_1 : certified 163751973 157593600 [47] := branch (takeCase row_3_1_1_1_1_1 (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_1_2 : certified 6058823001 5835110400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_1_3 : certified 224176451037 215903232000 [47] := branch (takeCase (fun _ => quick 12533120977 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_1_4 : certified 8294528688369 7988423731200 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_1_5 : certified 306897561469653 295571682201600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_1 : certified 4425729 4147200 [37, 47] := branch (takeCase row_3_1_1_1_1 (takeCase row_3_1_1_1_2 (takeCase row_3_1_1_1_3 (takeCase row_3_1_1_1_4 (takeCase row_3_1_1_1_5 (capEnd (by decide)))))))

private lemma row_3_1_1_2_1 : certified 3766295379 3631219200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2_2 : certified 139352929023 134450668800 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2_3 : certified 5156058373851 4974770304000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_2_4 : certified 190774159832487 184066596806400 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_2_5 : certified 7058643913802019 6810464177395200 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_2 : certified 101791767 95558400 [37, 47] := branch (takeCase row_3_1_1_2_1 (takeCase row_3_1_1_2_2 (takeCase row_3_1_1_2_3 (takeCase row_3_1_1_2_4 (takeCase row_3_1_1_2_5 (capEnd (by decide)))))))

private lemma row_3_1_1_3_1 : certified 86624793717 83524608000 [47] := branch (takeCase (fun _ => quick 14321647897 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3_2 : certified 3205117367529 3092608512000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3_3 : certified 118589342598573 114428712960000 [47] := branch (takeCase (fun _ => quick 184894817214913 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3_4 : certified 4387805676147201 4233864577536000 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_3 : certified 2341210641 2198016000 [37, 47] := branch (takeCase row_3_1_1_3_1 (takeCase row_3_1_1_3_2 (takeCase row_3_1_1_3_3 (takeCase row_3_1_1_3_4 (capEnd (by decide))))))

private lemma row_3_1_1_4_1 : certified 1992370255491 1921072550400 [47] := branch (takeCase (fun _ => quick 7390666217039 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4_2 : certified 73717699453167 71130238905600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4_3 : certified 2727554879767179 2631869394048000 [47] := branch (takeCase (fun _ => quick 25971222359571431 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_4 : certified 53847844743 50554540800 [37, 47] := branch (takeCase row_3_1_1_4_1 (takeCase row_3_1_1_4_2 (takeCase row_3_1_1_4_3 (capEnd (by decide)))))

private lemma row_3_1_1_5_1 : certified 45824515876293 44184675225600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5_2 : certified 1695507087422841 1635995737958400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 1238500429089 1162754611200 [37, 47] := branch (takeCase row_3_1_1_5_1 (takeCase row_3_1_1_5_2 (capEnd (by decide))))

private lemma row_3_1_1_6_1 : certified 1053963865154739 1016247536755200 [47] := branch (takeCase (fun _ => quick 719003201450591 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_6 : certified 28485509869047 26743356230400 [37, 47] := branch (takeCase row_3_1_1_6_1 (capEnd (by decide)))

private lemma row_3_1_1 : certified 192423 172800 [23, 37, 47] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase row_3_1_1_6 (capEnd (by decide))))))))

private lemma row_3_1_2_1_1 : certified 2783783541 2687846400 [47] := branch (takeCase (fun _ => quick 19852497689 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_1_2 : certified 102999991017 99521049600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_1_3 : certified 3810999667629 3682349568000 [47] := branch (takeCase (fun _ => quick 4753430610881 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_1_4 : certified 141006987702273 136247004748800 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_1_5 : certified 5217258544984101 5041139246438400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_1 : certified 75237393 70732800 [37, 47] := branch (takeCase row_3_1_2_1_1 (takeCase row_3_1_2_1_2 (takeCase row_3_1_2_1_3 (takeCase row_3_1_2_1_4 (takeCase row_3_1_2_1_5 (capEnd (by decide)))))))

private lemma row_3_1_2_2_1 : certified 64027021443 61932460800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2_2 : certified 2368999793391 2293130851200 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2_3 : certified 87652992355467 84847471296000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2_4 : certified 3243160717152279 3139358067753600 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_2 : certified 1730460039 1629801600 [37, 47] := branch (takeCase row_3_1_2_2_1 (takeCase row_3_1_2_2_2 (takeCase row_3_1_2_2_3 (takeCase row_3_1_2_2_4 (capEnd (by decide))))))

private lemma row_3_1_2_3_1 : certified 1472621493189 1424558592000 [47] := branch (takeCase (fun _ => quick 13963099797641 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3_2 : certified 54486995247993 52746156288000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3_3 : certified 2016018824175741 1951645271040000 [47] := branch (takeCase (fun _ => quick 17780982178330289 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 39800580897 37488384000 [37, 47] := branch (takeCase row_3_1_2_3_1 (takeCase row_3_1_2_3_2 (takeCase row_3_1_2_3_3 (capEnd (by decide)))))

private lemma row_3_1_2_4_1 : certified 33870294343347 32764959609600 [47] := branch (takeCase (fun _ => quick 118863217590367 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4_2 : certified 1253200890703839 1213165741334400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_4 : certified 915413360631 862235779200 [37, 47] := branch (takeCase row_3_1_2_4_1 (takeCase row_3_1_2_4_2 (capEnd (by decide))))

private lemma row_3_1_2_5_1 : certified 779016769896981 753594183014400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_5 : certified 21054507294513 19831425868800 [37, 47] := branch (takeCase row_3_1_2_5_1 (capEnd (by decide)))

private lemma row_3_1_2 : certified 3271191 2947200 [23, 37, 47] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase row_3_1_2_5 (capEnd (by decide)))))))

private lemma row_3_1_3_1_1 : certified 47324320197 45702144000 [47] := branch (takeCase (fun _ => quick 287613217417 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_3_1_2 : certified 1750999847289 1692182016000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_1_3 : certified 64786994349693 62611937280000 [47] := branch (takeCase (fun _ => quick 407171126818993 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_1_4 : certified 2397118790938641 2316642882048000 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_1 : certified 1279035681 1202688000 [37, 47] := branch (takeCase row_3_1_3_1_1 (takeCase row_3_1_3_1_2 (takeCase row_3_1_3_1_3 (takeCase row_3_1_3_1_4 (capEnd (by decide))))))

private lemma row_3_1_3_2_1 : certified 1088459364531 1053053568000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2_2 : certified 40272996487647 38990693952000 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2_3 : certified 1490100870042939 1442683388160000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_2 : certified 29417820663 27711936000 [37, 47] := branch (takeCase row_3_1_3_2_1 (takeCase row_3_1_3_2_2 (takeCase row_3_1_3_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_3_1 : certified 25034565384213 24222136320000 [47] := branch (takeCase (fun _ => quick 328207251073273 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3_2 : certified 926278919215881 896856468480000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_3 : certified 676609875249 637424640000 [37, 47] := branch (takeCase row_3_1_3_3_1 (takeCase row_3_1_3_3_2 (capEnd (by decide))))

private lemma row_3_1_3_4_1 : certified 575795003836899 557111039616000 [47] := branch (takeCase (fun _ => quick 7869376881424751 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_4 : certified 15562027130727 14660816832000 [37, 47] := branch (takeCase row_3_1_3_4_1 (capEnd (by decide)))

private lemma row_3_1_3 : certified 55610247 50112000 [23, 37, 47] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase row_3_1_3_4 (capEnd (by decide))))))

private lemma row_3_1_4_1_1 : certified 804513443349 776945203200 [47] := branch (takeCase (fun _ => quick 11792979671801 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_4_1_2 : certified 29766997403913 28767418444800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_1_3 : certified 1101378903944781 1064414928384000 [47] := branch (takeCase (fun _ => quick 3538810703482529 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_1 : certified 21743606577 20445926400 [37, 47] := branch (takeCase row_3_1_4_1_1 (takeCase row_3_1_4_1_2 (takeCase row_3_1_4_1_3 (capEnd (by decide)))))

private lemma row_3_1_4_2_1 : certified 18503809197027 17902112390400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2_2 : certified 684640940289999 662849266665600 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_2 : certified 500102951271 471108220800 [37, 47] := branch (takeCase row_3_1_4_2_1 (takeCase row_3_1_4_2_2 (capEnd (by decide))))

private lemma row_3_1_4_3_1 : certified 425587611531621 411780957696000 [47] := branch (takeCase (fun _ => quick 2818221382091369 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_3 : certified 11502367879233 10836340992000 [37, 47] := branch (takeCase row_3_1_4_3_1 (capEnd (by decide)))

private lemma row_3_1_4 : certified 945374199 851913600 [23, 37, 47] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase row_3_1_4_3 (capEnd (by decide)))))

private lemma row_3_1_5_1_1 : certified 13676728536933 13208077209600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_1_2 : certified 506038955866521 489046437734400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_1 : certified 369641311809 347580979200 [37, 47] := branch (takeCase row_3_1_5_1_1 (takeCase row_3_1_5_1_2 (capEnd (by decide))))

private lemma row_3_1_5_2_1 : certified 314564756349459 304336112371200 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_2 : certified 8501750171607 8008845062400 [37, 47] := branch (takeCase row_3_1_5_2_1 (capEnd (by decide)))

private lemma row_3_1_5_3_1 : certified 7234989396037557 7000280921088000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_3 : certified 195540253946961 184217918976000 [37, 47] := branch (takeCase row_3_1_5_3_1 (capEnd (by decide)))

private lemma row_3_1_5 : certified 16071361383 14482540800 [23, 37, 47] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (takeCase row_3_1_5_3 (capEnd (by decide)))))

private lemma row_3_1_6_1_1 : certified 232504385127861 224537321318400 [47] := branch (takeCase (fun _ => quick 1286048890619609 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6_1_2 : certified 8602662249730857 8313789765657600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6_1 : certified 6283902300753 5908876876800 [37, 47] := branch (takeCase row_3_1_6_1_1 (takeCase row_3_1_6_1_2 (capEnd (by decide))))

private lemma row_3_1_6_2_1 : certified 5347600857940803 5173714112044800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6_2 : certified 144529752917319 136150371369600 [37, 47] := branch (takeCase row_3_1_6_2_1 (capEnd (by decide)))

private lemma row_3_1_6 : certified 273213143511 246203203200 [23, 37, 47] := branch (takeCase row_3_1_6_1 (takeCase row_3_1_6_2 (capEnd (by decide))))

private lemma row_3_1_7_1_1 : certified 3952574547173637 3817134471168000 [47] := branch (takeCase (fun _ => quick 37930804277666377 (by decide)) (capEnd (by decide)))

private lemma row_3_1_7_1 : certified 106826339112801 100450907136000 [37, 47] := branch (takeCase row_3_1_7_1_1 (capEnd (by decide)))

private lemma row_3_1_7 : certified 4644623439687 4185454464000 [23, 37, 47] := branch (takeCase row_3_1_7_1 (capEnd (by decide)))

private lemma row_3_1 : certified 11319 9600 [17, 23, 37, 47] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (capEnd (by decide)))))))))

private lemma row_3_2_1_1_1 : certified 1801271703 1746662400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))))))

private lemma row_3_2_1_1_2 : certified 66647053011 64672473600 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_1_3 : certified 2465940961407 2392927488000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_1_4 : certified 91239815572059 88538363020800 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 8547 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_1_5 : certified 3375873176166183 3275919477734400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_1 : certified 48683019 45964800 [37, 47] := branch (takeCase row_3_2_1_1_1 (takeCase row_3_2_1_1_2 (takeCase row_3_2_1_1_3 (takeCase row_3_2_1_1_4 (takeCase row_3_2_1_1_5 (capEnd (by decide)))))))

private lemma row_3_2_1_2_1 : certified 41429249169 40246012800 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2_2 : certified 1532882219253 1490161579200 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (takeCase (fun _ => quick 38073 (by decide)) (takeCase (fun _ => quick 17493 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2_3 : certified 56716642112361 55137037536000 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2_4 : certified 2098515758157357 2040071447937600 [47] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_2 : certified 1119709437 1059105600 [37, 47] := branch (takeCase row_3_2_1_2_1 (takeCase row_3_2_1_2_2 (takeCase row_3_2_1_2_3 (takeCase row_3_2_1_2_4 (capEnd (by decide))))))

private lemma row_3_2_1_3_1 : certified 952872730887 925731072000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3_2 : certified 35256291042819 34276411008000 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3_3 : certified 1304482768584303 1268251568640000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_3 : certified 25753317051 24361344000 [37, 47] := branch (takeCase row_3_2_1_3_1 (takeCase row_3_2_1_3_2 (takeCase row_3_2_1_3_3 (capEnd (by decide)))))

private lemma row_3_2_1_4_1 : certified 21916072810401 21291887433600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4_2 : certified 810894693984837 788360147870400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_4 : certified 592326292173 560312827200 [37, 47] := branch (takeCase row_3_2_1_4_1 (takeCase row_3_2_1_4_2 (capEnd (by decide))))

private lemma row_3_2_1_5_1 : certified 504069674639223 489713483750400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_5 : certified 13623504719979 12887196940800 [37, 47] := branch (takeCase row_3_2_1_5_1 (capEnd (by decide)))

private lemma row_3_2_1 : certified 2116653 1915200 [23, 37, 47] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase row_3_2_1_5 (capEnd (by decide)))))))

private lemma row_3_2_2_1_1 : certified 30621618951 29790297600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_2_1_2 : certified 1132999901187 1103024966400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_1_3 : certified 41920996343919 40812707712000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_1_4 : certified 1551076864725003 1510070969299200 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_1 : certified 827611323 783955200 [37, 47] := branch (takeCase row_3_2_2_1_1 (takeCase row_3_2_2_1_2 (takeCase row_3_2_2_1_3 (takeCase row_3_2_2_1_4 (capEnd (by decide))))))

private lemma row_3_2_2_2_1 : certified 704297235873 686418107200 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 1813 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2_2 : certified 26058997727301 25415533600800 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (takeCase (fun _ => quick 38073 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2_3 : certified 964182915910137 940392806864000 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_2 : certified 19035060429 18063634400 [37, 47] := branch (takeCase row_3_2_2_2_1 (takeCase row_3_2_2_2_2 (takeCase row_3_2_2_2_3 (capEnd (by decide)))))

private lemma row_3_2_2_3_1 : certified 16198836425079 15788857728000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3_2 : certified 599356947727923 584603232192000 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_3 : certified 437806389867 415496256000 [37, 47] := branch (takeCase row_3_2_2_3_1 (takeCase row_3_2_2_3_2 (capEnd (by decide))))

private lemma row_3_2_2_4_1 : certified 372573237776817 363144969006400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_4 : certified 10069546966941 9556446552800 [37, 47] := branch (takeCase row_3_2_2_4_1 (capEnd (by decide)))

private lemma row_3_2_2_5_1 : certified 8569184468866791 8352335528409600 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_5 : certified 231599580239643 219798303379200 [37, 47] := branch (takeCase row_3_2_2_5_1 (capEnd (by decide)))

private lemma row_3_2_2 : certified 35983101 32664800 [23, 37, 47] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase row_3_2_2_4 (takeCase row_3_2_2_5 (capEnd (by decide)))))))

private lemma row_3_2_3_1_1 : certified 520567522167 506532096000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_3_1_2 : certified 19260998320179 18755017344000 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_1_3 : certified 712656937846623 693948971520000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_1 : certified 14069392491 13329792000 [37, 47] := branch (takeCase row_3_2_3_1_1 (takeCase row_3_2_3_1_2 (takeCase row_3_2_3_1_3 (capEnd (by decide)))))

private lemma row_3_2_3_2_1 : certified 11973053009841 11671343712000 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2_2 : certified 443002961364117 432146857968000 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_2 : certified 323596027293 307140624000 [37, 47] := branch (takeCase row_3_2_3_2_1 (takeCase row_3_2_3_2_2 (capEnd (by decide))))

private lemma row_3_2_3_3_1 : certified 275380219226343 268462010880000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_3 : certified 7442708627739 7064789760000 [37, 47] := branch (takeCase row_3_2_3_3_1 (capEnd (by decide)))

private lemma row_3_2_3_4_1 : certified 6333745042205889 6174647355744000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_4 : certified 171182298437997 162490719888000 [37, 47] := branch (takeCase row_3_2_3_4_1 (capEnd (by decide)))

private lemma row_3_2_3 : certified 611712717 555408000 [23, 37, 47] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase row_3_2_3_3 (takeCase row_3_2_3_4 (capEnd (by decide))))))

private lemma row_3_2_4_1_1 : certified 8849647876839 8611142668800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_1_2 : certified 327436971443043 318838887763200 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_1 : certified 239179672347 226609017600 [37, 47] := branch (takeCase row_3_2_4_1_1 (takeCase row_3_2_4_1_2 (capEnd (by decide))))

private lemma row_3_2_4_2_1 : certified 203541901167297 198415078993600 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_2_2 : certified 7531050343189989 7346579372210400 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_2 : certified 5501132463981 5221449447200 [37, 47] := branch (takeCase row_3_2_4_2_1 (takeCase row_3_2_4_2_2 (capEnd (by decide))))

private lemma row_3_2_4_3_1 : certified 4681463726847831 4563905614464000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_3 : certified 126526046671563 120102779328000 [37, 47] := branch (takeCase row_3_2_4_3_1 (capEnd (by decide)))

private lemma row_3_2_4 : certified 10399116189 9442042400 [23, 37, 47] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase row_3_2_4_3 (capEnd (by decide)))))

private lemma row_3_2_5_1_1 : certified 150444013906263 146389522406400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_3_2_5_1_2 : certified 5566428514531731 5420264684889600 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5_1 : certified 4066054429899 3852355852800 [37, 47] := branch (takeCase row_3_2_5_1_1 (takeCase row_3_2_5_1_2 (capEnd (by decide))))

private lemma row_3_2_5_2_1 : certified 3460212319844049 3373058578780800 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5_2 : certified 93519251887677 88764699441600 [37, 47] := branch (takeCase row_3_2_5_2_1 (capEnd (by decide)))

private lemma row_3_2_5 : certified 176784975213 160514827200 [23, 37, 47] := branch (takeCase row_3_2_5_1 (takeCase row_3_2_5_2 (capEnd (by decide))))

private lemma row_3_2_6_1_1 : certified 2557548236406471 2488621977945600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_2_6_1 : certified 69122925308283 65490052051200 [37, 47] := branch (takeCase row_3_2_6_1_1 (capEnd (by decide)))

private lemma row_3_2_6 : certified 3005344578621 2728752168800 [23, 37, 47] := branch (takeCase row_3_2_6_1 (capEnd (by decide)))

private lemma row_3_2 : certified 124509 106400 [17, 23, 37, 47] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (capEnd (by decide))))))))

private lemma row_3_3_1_1_1 : certified 19813988733 19226419200 [47] := branch (takeCase (fun _ => quick 62321080753 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_3_3_1_1_2 : certified 733117583121 711883468800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_1_3 : certified 27125350575477 26340194304000 [47] := branch (takeCase (fun _ => quick 179917084480537 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_1_4 : certified 1003637971292649 974587695206400 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_1 : certified 535513209 505958400 [37, 47] := branch (takeCase row_3_3_1_1_1 (takeCase row_3_3_1_1_2 (takeCase row_3_3_1_1_3 (takeCase row_3_3_1_1_4 (capEnd (by decide))))))

private lemma row_3_3_1_2_1 : certified 455721740859 443008742400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2_2 : certified 16861704411783 16402981593600 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2_3 : certified 623883063235971 606921977088000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_2 : certified 12316803807 11658124800 [37, 47] := branch (takeCase row_3_3_1_2_1 (takeCase row_3_3_1_2_2 (takeCase row_3_3_1_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_3_1 : certified 10481600039757 10190002176000 [47] := branch (takeCase (fun _ => quick 43780818673057 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3_2 : certified 387819201471009 377298238464000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_3 : certified 283286487561 268157952000 [37, 47] := branch (takeCase row_3_3_1_3_1 (takeCase row_3_3_1_3_2 (capEnd (by decide))))

private lemma row_3_3_1_4_1 : certified 241076800914411 234370851148800 [47] := branch (takeCase (fun _ => quick 124025827601159 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_4 : certified 6515589213903 6167653977600 [37, 47] := branch (takeCase row_3_3_1_4_1 (capEnd (by decide)))

private lemma row_3_3_1_5_1 : certified 5544766421031453 5390530377523200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_5 : certified 149858551919769 141856062566400 [37, 47] := branch (takeCase row_3_3_1_5_1 (capEnd (by decide)))

private lemma row_3_3_1 : certified 23283183 21081600 [23, 37, 47] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase row_3_3_1_4 (takeCase row_3_3_1_5 (capEnd (by decide)))))))

private lemma row_3_3_2_1_1 : certified 336837808461 327917260800 [47] := branch (takeCase (fun _ => quick 1362835554209 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_2_1_2 : certified 12462998913057 12141568051200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_1_3 : certified 461130959783109 449246647296000 [47] := branch (takeCase (fun _ => quick 1911209142983561 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_1 : certified 9103724553 8629401600 [37, 47] := branch (takeCase row_3_3_2_1_1 (takeCase row_3_3_2_1_2 (takeCase row_3_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_3_2_2_1 : certified 7747269594603 7555760217600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2_2 : certified 286648975000311 279761963846400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_2 : certified 209385664719 198835795200 [37, 47] := branch (takeCase row_3_3_2_2_1 (takeCase row_3_3_2_2_2 (capEnd (by decide))))

private lemma row_3_3_2_3_1 : certified 178187200675869 173796148224000 [47] := branch (takeCase (fun _ => quick 524729702143121 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_3_2 : certified 6592926425007153 6435031067136000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_3 : certified 4815870288537 4573582848000 [37, 47] := branch (takeCase row_3_3_2_3_1 (takeCase row_3_3_2_3_2 (capEnd (by decide))))

private lemma row_3_3_2_4_1 : certified 4098305615544987 3997325072371200 [47] := branch (takeCase (fun _ => quick 5828271024927127 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_4 : certified 110765016636351 105192765062400 [37, 47] := branch (takeCase row_3_3_2_4_1 (capEnd (by decide)))

private lemma row_3_3_2 : certified 395814111 359558400 [23, 37, 47] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase row_3_3_2_3 (takeCase row_3_3_2_4 (capEnd (by decide))))))

private lemma row_3_3_3_1_1 : certified 5726242743837 5575661568000 [47] := branch (takeCase (fun _ => quick 86759399020177 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_1_2 : certified 211870981521969 206446205952000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_1_3 : certified 7839226316312853 7638656348160000 [47] := branch (takeCase (fun _ => quick 18325377242455033 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_1 : certified 154763317401 146727936000 [37, 47] := branch (takeCase row_3_3_3_1_1 (takeCase row_3_3_3_1_2 (takeCase row_3_3_3_1_3 (capEnd (by decide)))))

private lemma row_3_3_3_2_1 : certified 131703583108251 128472535296000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_2_2 : certified 4873032575005287 4756864662144000 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_2 : certified 3559556300223 3380856192000 [37, 47] := branch (takeCase row_3_3_3_2_1 (takeCase row_3_3_3_2_2 (capEnd (by decide))))

private lemma row_3_3_3_3_1 : certified 3029182411489773 2955100631040000 [47] := branch (takeCase (fun _ => quick 40766365870787713 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_3 : certified 81869794905129 77765806080000 [37, 47] := branch (takeCase row_3_3_3_3_1 (capEnd (by decide)))

private lemma row_3_3_3 : certified 6728839887 6113664000 [23, 37, 47] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase row_3_3_3_3 (capEnd (by decide)))))

private lemma row_3_3_4_1_1 : certified 97346126645229 94787314790400 [47] := branch (takeCase (fun _ => quick 572648288087681 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_3_4_1_2 : certified 3601806685873473 3509625050265600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4_1 : certified 2630976395817 2494403020800 [37, 47] := branch (takeCase row_3_3_4_1_1 (takeCase row_3_3_4_1_2 (capEnd (by decide))))

private lemma row_3_3_4_2_1 : certified 2238960912840267 2184057711628800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4_2 : certified 60512457103791 57475202937600 [37, 47] := branch (takeCase row_3_3_4_2_1 (capEnd (by decide)))

private lemma row_3_3_4 : certified 114390278079 103933459200 [23, 37, 47] := branch (takeCase row_3_3_4_1 (takeCase row_3_3_4_2 (capEnd (by decide))))

private lemma row_3_3_5_1_1 : certified 1654884152968893 1611385419571200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_3_5_1 : certified 44726598728889 42404879462400 [37, 47] := branch (takeCase row_3_3_5_1_1 (capEnd (by decide)))

private lemma row_3_3_5 : certified 1944634727343 1766869977600 [23, 37, 47] := branch (takeCase row_3_3_5_1 (capEnd (by decide)))

private lemma row_3_3 : certified 1369599 1171200 [17, 23, 37, 47] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (capEnd (by decide)))))))

private lemma row_3_4_1_1_1 : certified 217953876063 211503744000 [47] := branch (takeCase (fun _ => quick 129123423923 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_1_2 : certified 8064293414331 7831204416000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_1_3 : certified 298378856330247 289760129280000 [47] := branch (takeCase (fun _ => quick 3991304705285867 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_1 : certified 5890645299 5565888000 [37, 47] := branch (takeCase row_3_4_1_1_1 (takeCase row_3_4_1_1_2 (takeCase row_3_4_1_1_3 (capEnd (by decide)))))

private lemma row_3_4_1_2_1 : certified 5012939149449 4873398768000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2_2 : certified 185478748529613 180444001752000 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2_3 : certified 6862713695595681 6676556312160000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_2 : certified 135484841877 128247336000 [37, 47] := branch (takeCase row_3_4_1_2_1 (takeCase row_3_4_1_2_2 (takeCase row_3_4_1_2_3 (capEnd (by decide)))))

private lemma row_3_4_1_3_1 : certified 115297600437327 112096984320000 [47] := branch (takeCase (fun _ => quick 66638716717187 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_3_2 : certified 4266011216181099 4150538340480000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_3 : certified 3116151363171 2949920640000 [37, 47] := branch (takeCase row_3_4_1_3_1 (takeCase row_3_4_1_3_2 (capEnd (by decide))))

private lemma row_3_4_1_4_1 : certified 2651844810058521 2578239452016000 [47] := branch (takeCase (fun _ => quick 34959426912113269 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_4 : certified 71671481352933 67848406632000 [37, 47] := branch (takeCase row_3_4_1_4_1 (capEnd (by decide)))

private lemma row_3_4_1 : certified 256115013 231912000 [23, 37, 47] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase row_3_4_1_4 (capEnd (by decide))))))

private lemma row_3_4_2_1_1 : certified 3705215893071 3607313856000 [47] := branch (takeCase (fun _ => quick 50591549746819 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_2_1_2 : certified 137092988043627 133565541984000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_1_3 : certified 5072440557614199 4942019982720000 [47] := branch (takeCase (fun _ => quick 14567492815285051 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_1 : certified 100140970083 94929312000 [37, 47] := branch (takeCase row_3_4_2_1_1 (takeCase row_3_4_2_1_2 (takeCase row_3_4_2_1_3 (capEnd (by decide)))))

private lemma row_3_4_2_2_1 : certified 85219965540633 83118523432000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 259 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2_2 : certified 3153138725003421 3077572696548000 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 2303242311909 2187329564000 [37, 47] := branch (takeCase row_3_4_2_2_1 (takeCase row_3_4_2_2_2 (capEnd (by decide))))

private lemma row_3_4_2_3_1 : certified 1960059207434559 1911876343680000 [47] := branch (takeCase (fun _ => quick 25699772434781011 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_3 : certified 52974573173907 50312535360000 [37, 47] := branch (takeCase row_3_4_2_3_1 (capEnd (by decide)))

private lemma row_3_4_2 : certified 4353955221 3955388000 [23, 37, 47] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase row_3_4_2_3 (capEnd (by decide)))))

private lemma row_3_4_3_1_1 : certified 62988670182207 61336085760000 [47] := branch (takeCase (fun _ => quick 744107210529107 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_4_3_1_2 : certified 2330580796741659 2271049280640000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3_1 : certified 1702396491411 1614107520000 [37, 47] := branch (takeCase row_3_4_3_1_1 (takeCase row_3_4_3_1_2 (capEnd (by decide))))

private lemma row_3_4_3_2_1 : certified 1448739414190761 1413285642720000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3_2 : certified 39155119302453 37191727440000 [37, 47] := branch (takeCase row_3_4_3_2_1 (capEnd (by decide)))

private lemma row_3_4_3 : certified 74017238757 67254480000 [23, 37, 47] := branch (takeCase row_3_4_3_1 (takeCase row_3_4_3_2 (capEnd (by decide))))

private lemma row_3_4_4_1_1 : certified 1070807393097519 1042725208128000 [47] := branch (takeCase (fun _ => quick 7078280477140771 (by decide)) (capEnd (by decide)))

private lemma row_3_4_4_1 : certified 28940740353987 27440137056000 [37, 47] := branch (takeCase row_3_4_4_1_1 (capEnd (by decide)))

private lemma row_3_4_4 : certified 1258293058869 1143339044000 [23, 37, 47] := branch (takeCase row_3_4_4_1 (capEnd (by decide)))

private lemma row_3_4 : certified 15065589 12884000 [17, 23, 37, 47] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (capEnd (by decide))))))

private lemma row_3_5_1_1_1 : certified 2397492636693 2326554316800 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 13209 (by decide)) (capEnd (by decide)))))

private lemma row_3_5_1_1_2 : certified 88707227557641 86143734835200 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 201243 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_1_3 : certified 3282167419632717 3187379414016000 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_1 : certified 64797098289 61225113600 [37, 47] := branch (takeCase row_3_5_1_1_1 (takeCase row_3_5_1_1_2 (takeCase row_3_5_1_1_3 (capEnd (by decide)))))

private lemma row_3_5_1_2_1 : certified 55142330643939 53607689049600 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2_2 : certified 2040266233825743 1984895223494400 [47] := branch (takeCase (fun _ => quick 38073 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 1490333260647 1410728659200 [37, 47] := branch (takeCase row_3_5_1_2_1 (takeCase row_3_5_1_2_2 (capEnd (by decide))))

private lemma row_3_5_1_3_1 : certified 1268273604810597 1233073787904000 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_3 : certified 34277664994881 32449310208000 [37, 47] := branch (takeCase row_3_5_1_3_1 (capEnd (by decide)))

private lemma row_3_5_1 : certified 2817265143 2551046400 [23, 37, 47] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase row_3_5_1_3 (capEnd (by decide)))))

private lemma row_3_5_2_1_1 : certified 40757374823781 39680676403200 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_3_5_2_1_2 : certified 1508022868479897 1469229255244800 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2_1 : certified 1101550670913 1044228326400 [37, 47] := branch (takeCase row_3_5_2_1_1 (takeCase row_3_5_2_1_2 (capEnd (by decide))))

private lemma row_3_5_2_2_1 : certified 937419620946963 914308918790400 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2_2 : certified 25335665430999 24060761020800 [37, 47] := branch (takeCase row_3_5_2_2_1 (capEnd (by decide)))

private lemma row_3_5_2 : certified 47893507431 43509513600 [23, 37, 47] := branch (takeCase row_3_5_2_1 (takeCase row_3_5_2_2 (capEnd (by decide))))

private lemma row_3_5_3_1_1 : certified 692875372004277 674700751872000 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_3_5_3_1 : certified 18726361405521 17755282944000 [37, 47] := branch (takeCase row_3_5_3_1_1 (capEnd (by decide)))

private lemma row_3_5_3 : certified 814189626327 739803456000 [23, 37, 47] := branch (takeCase row_3_5_3_1 (capEnd (by decide)))

private lemma row_3_5 : certified 165721479 141724800 [17, 23, 37, 47] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (capEnd (by decide)))))

private lemma row_3_6_1_1_1 : certified 26372419003623 25592110617600 [47] := branch (takeCase (fun _ => quick 302135910202763 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_3_6_1_1_2 : certified 975779503134051 947581569446400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_1 : certified 712768081179 673476595200 [37, 47] := branch (takeCase row_3_6_1_1_1 (takeCase row_3_6_1_1_2 (capEnd (by decide))))

private lemma row_3_6_1_2_1 : certified 606565637083329 589684882147200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_2 : certified 16393665867117 15518023214400 [37, 47] := branch (takeCase row_3_6_1_2_1 (capEnd (by decide)))

private lemma row_3_6_1 : certified 30989916573 28061524800 [23, 37, 47] := branch (takeCase row_3_6_1_1 (takeCase row_3_6_1_2 (capEnd (by decide))))

private lemma row_3_6_2_1_1 : certified 448331123061591 436487664422400 [47] := branch (takeCase (fun _ => quick 1042795274878939 (by decide)) (capEnd (by decide)))

private lemma row_3_6_2_1 : certified 12117057380043 11486517484800 [37, 47] := branch (takeCase row_3_6_2_1_1 (capEnd (by decide)))

private lemma row_3_6_2 : certified 526828581741 478604895200 [23, 37, 47] := branch (takeCase row_3_6_2_1 (capEnd (by decide)))

private lemma row_3_6_3_1_1 : certified 7621629092047047 7421712079104000 [47] := branch (takeCase (fun _ => quick 13370576569249067 (by decide)) (capEnd (by decide)))

private lemma row_3_6_3_1 : certified 205989975460731 195308212608000 [37, 47] := branch (takeCase row_3_6_3_1_1 (capEnd (by decide)))

private lemma row_3_6_3 : certified 8956085889597 8137842192000 [23, 37, 47] := branch (takeCase row_3_6_3_1 (capEnd (by decide)))

private lemma row_3_6 : certified 1822936269 1558973600 [17, 23, 37, 47] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1_1_1 : certified 290096609039853 281513229926400 [47] := branch (takeCase (fun _ => quick 2671566056188033 (by decide)) (capEnd (by decide)))

private lemma row_3_7_1_1 : certified 7840448892969 7408242892800 [37, 47] := branch (takeCase row_3_7_1_1_1 (capEnd (by decide)))

private lemma row_3_7_1_2_1 : certified 6672222007916619 6486534006220800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_7_1_2 : certified 180330324538287 170698263321600 [37, 47] := branch (takeCase row_3_7_1_2_1 (capEnd (by decide)))

private lemma row_3_7_1 : certified 340889082303 308676787200 [23, 37, 47] := branch (takeCase row_3_7_1_1 (takeCase row_3_7_1_2 (capEnd (by decide))))

private lemma row_3_7_2_1_1 : certified 4931642353677501 4801364532633600 [47] := branch (takeCase (fun _ => quick 57210498876232049 (by decide)) (capEnd (by decide)))

private lemma row_3_7_2_1 : certified 133287631180473 126351698227200 [37, 47] := branch (takeCase row_3_7_2_1_1 (capEnd (by decide)))

private lemma row_3_7_2 : certified 5795114399151 5264654092800 [23, 37, 47] := branch (takeCase row_3_7_2_1 (capEnd (by decide)))

private lemma row_3_7 : certified 20052298959 17148710400 [17, 23, 37, 47] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1_1_1 : certified 3191062699438383 3096645542323200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_8_1_1 : certified 86244937822659 81490672166400 [37, 47] := branch (takeCase row_3_8_1_1_1 (capEnd (by decide)))

private lemma row_3_8_1 : certified 3749779905333 3395444673600 [23, 37, 47] := branch (takeCase row_3_8_1_1 (capEnd (by decide)))

private lemma row_3_8 : certified 220575288549 188635815200 [17, 23, 37, 47] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3 : certified 1029 800 [11, 17, 23, 37, 47] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_1_11_49 : safe 53874399117 52970360832 1 49 35 :=
  scan_sound 53874399117 52970360832 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(830827804541,0),(57950119675,0),(3,0),(5,0),(51,0),(3,0),(317375493689,0),(111,0),(3,0),(7,0),(651782160001,0),(3,0),(21,0),(5,0),(3,0),(663856281191,0),(7,0),(3,0),(5,0),(147,0),(3,0),(51,0),(118661130841,0),(3,0),(763070866733,0),(33,0),(3,0),(578174438975,0),(5,0),(3,0)] (by decide)
private lemma b_4_1_1_1_1_11 : barrier 53874399117 52970360832 1 := block (n:=35) z_4_1_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_1_12_49 : safe 53874399117 52970360832 2 49 35 :=
  scan_sound 53874399117 52970360832 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17628501938071,0),(3,0),(5,0),(147,0),(3,0),(63494296933759,0),(89186654780575,0),(3,0),(7,0),(147,0),(3,0),(58216713309175,0),(5,0),(3,0),(115095785096383,0),(7,0),(3,0),(5,0),(85260721238671,0),(3,0),(109970344898023,0),(142451652060991,0),(3,0),(21,0),(21,0),(3,0),(99362356797871,0),(5,0),(3,0)] (by decide)
private lemma b_4_1_1_1_1_12 : barrier 53874399117 52970360832 2 := block (n:=35) z_4_1_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_1_13_49 : safe 53874399117 52970360832 3 49 35 :=
  scan_sound 53874399117 52970360832 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(1534786795866211,0),(3,0),(5,0),(51,0),(3,0),(4232760574022921,0),(111,0),(3,0),(7,0),(3860925198473761,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(147,0),(3,0),(51,0),(7234256087702377,0),(3,0),(13607909359995413,0),(33,0),(3,0),(8287413338162207,0),(5,0),(3,0)] (by decide)
private lemma b_4_1_1_1_1_13 : barrier 53874399117 52970360832 3 := block (n:=35) z_4_1_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_1_14_49 : safe 53874399117 52970360832 4 49 33 :=
  scan_sound 53874399117 52970360832 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(96212612237284639,0),(3,0),(5,0),(257438813893012255,0),(3,0),(33,0),(404279685415003759,0),(3,0),(7,0),(125752247052718735,0),(3,0),(490215243074311135,0),(5,0),(3,0),(761887942084148911,0),(7,0),(3,0),(5,0),(33,0),(3,0),(137193802696694719,0),(33,0),(3,0),(1862881291679776639,0),(1414185006281716447,0),(3,0),(33,0)] (by decide)
private lemma b_4_1_1_1_1_14 : barrier 53874399117 52970360832 4 := block (n:=33) z_4_1_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_1_15_49 : safe 53874399117 52970360832 5 49 2 :=
  scan_sound 53874399117 52970360832 5 49 [(7,0),(3,0)] (by decide)
private lemma b_4_1_1_1_1_15 : barrier 53874399117 52970360832 5 := block (n:=2) z_4_1_1_1_1_15_49 (by decide)
private lemma b_4_1_1_1_1_16 : barrier 53874399117 52970360832 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_4_1_1_1_1_1 : certified 53874399117 52970360832 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_4_1_1_1_1_11
  · exact b_4_1_1_1_1_12
  · exact b_4_1_1_1_1_13
  · exact b_4_1_1_1_1_14
  · exact b_4_1_1_1_1_15
  · exact b_4_1_1_1_1_16

private lemma row_4_1_1_1_1 : certified 1146263811 1103549184 [47] := branch (takeCase row_4_1_1_1_1_1 (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))))))

private lemma row_4_1_1_1_2 : certified 42411761007 40860360576 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_1_3 : certified 1569235157259 1511862382080 [47] := branch (takeCase (fun _ => quick 3512993864551 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_1_4 : certified 58061700818583 55938937177728 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_1_5 : certified 2148282930287571 2069740704616704 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_1 : certified 30980103 29040768 [37, 47] := branch (takeCase row_4_1_1_1_1 (takeCase row_4_1_1_1_2 (takeCase row_4_1_1_1_3 (takeCase row_4_1_1_1_4 (takeCase row_4_1_1_1_5 (capEnd (by decide)))))))

private lemma row_4_1_1_2_1 : certified 26364067653 25427612448 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2_2 : certified 975470503161 941490808272 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2_3 : certified 36092408616957 34835829053760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2_4 : certified 1335419118827409 1288926344136816 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_2 : certified 712542369 669147696 [37, 47] := branch (takeCase row_4_1_1_2_1 (takeCase row_4_1_1_2_2 (takeCase row_4_1_1_2_3 (takeCase row_4_1_1_2_4 (capEnd (by decide))))))

private lemma row_4_1_1_3_1 : certified 606373556019 584881067520 [47] := branch (takeCase (fun _ => quick 4628354665951 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3_2 : certified 22435821572703 21655991105280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3_3 : certified 830125398190011 801287062502400 [47] := branch (takeCase (fun _ => quick 6481500712979959 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_3 : certified 16388474487 15391607040 [37, 47] := branch (takeCase row_4_1_1_3_1 (takeCase row_4_1_1_3_2 (takeCase row_4_1_1_3_3 (capEnd (by decide)))))

private lemma row_4_1_1_4_1 : certified 13946591788437 13452310534176 [47] := branch (takeCase (fun _ => quick 34636157640569 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4_2 : certified 516023896172169 498089497936464 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_4 : certified 376934913201 354008171952 [37, 47] := branch (takeCase row_4_1_1_4_1 (takeCase row_4_1_1_4_2 (capEnd (by decide))))

private lemma row_4_1_1_5_1 : certified 320771611134051 309403188267264 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_5 : certified 8669503003623 8142189164928 [37, 47] := branch (takeCase row_4_1_1_5_1 (capEnd (by decide)))

private lemma row_4_1_1_6_1 : certified 7377747056083173 7116273376128288 [47] := branch (takeCase (fun _ => quick 32843306812926185 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_6 : certified 199398569083329 187270352003376 [37, 47] := branch (takeCase row_4_1_1_6_1 (capEnd (by decide)))

private lemma row_4_1_1 : certified 1346961 1210032 [23, 37, 47] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase row_4_1_1_5 (takeCase row_4_1_1_6 (capEnd (by decide))))))))

private lemma row_4_1_2_1_1 : certified 19486484787 18821644416 [47] := branch (takeCase (fun _ => quick 32755641311 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_2_1_2 : certified 720999937119 696896149824 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_1_3 : certified 26676997673403 25785652849920 [47] := branch (takeCase (fun _ => quick 291037585452023 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_1_4 : certified 987048913915911 954069650753472 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_1 : certified 526661751 495306432 [37, 47] := branch (takeCase row_4_1_2_1_1 (takeCase row_4_1_2_1_2 (takeCase row_4_1_2_1_3 (takeCase row_4_1_2_1_4 (capEnd (by decide))))))

private lemma row_4_1_2_2_1 : certified 448189150101 433682056752 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2_2 : certified 16582998553737 16057648785528 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2_3 : certified 613570946488269 594144417750240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_2 : certified 12113220273 11412685704 [37, 47] := branch (takeCase row_4_1_2_2_1 (takeCase row_4_1_2_2_2 (takeCase row_4_1_2_2_3 (capEnd (by decide)))))

private lemma row_4_1_2_3_1 : certified 10308350452323 9975471540480 [47] := branch (takeCase (fun _ => quick 63210046324463 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3_2 : certified 381408966735951 369354959406720 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_3 : certified 278604066279 262512408960 [37, 47] := branch (takeCase row_4_1_2_3_1 (takeCase row_4_1_2_3_2 (capEnd (by decide))))

private lemma row_4_1_2_4_1 : certified 237092060403429 229436629666224 [47] := branch (takeCase (fun _ => quick 213757445653993 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_4_2 : certified 8772406234926873 8495193103694136 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_4 : certified 6407893524417 6037806043848 [37, 47] := branch (takeCase row_4_1_2_4_1 (takeCase row_4_1_2_4_2 (capEnd (by decide))))

private lemma row_4_1_2_5_1 : certified 5453117389278867 5277043266558336 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_5 : certified 147381551061591 138869559646272 [37, 47] := branch (takeCase row_4_1_2_5_1 (capEnd (by decide)))

private lemma row_4_1_2 : certified 22898337 20637768 [23, 37, 47] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase row_4_1_2_4 (takeCase row_4_1_2_5 (capEnd (by decide)))))))

private lemma row_4_1_3_1_1 : certified 331270241379 320029263360 [47] := branch (takeCase (fun _ => quick 1152041434351 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_3_1_2 : certified 12256998931023 11849504567040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_1_3 : certified 453508960447851 438440090803200 [47] := branch (takeCase (fun _ => quick 192693523358599 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_1 : certified 8953249767 8421822720 [37, 47] := branch (takeCase row_4_1_3_1_1 (takeCase row_4_1_3_1_2 (takeCase row_4_1_3_1_3 (capEnd (by decide)))))

private lemma row_4_1_3_2_1 : certified 7619215551717 7374007609920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2_2 : certified 281910975413529 273032334398880 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_2 : certified 205924744641 194052831840 [37, 47] := branch (takeCase row_4_1_3_2_1 (takeCase row_4_1_3_2_2 (capEnd (by decide))))

private lemma row_4_1_3_3_1 : certified 175241957689491 169615509580800 [47] := branch (takeCase (fun _ => quick 2488201266794239 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_3_2 : certified 6483952434511167 6280237420531200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_3 : certified 4736269126743 4463566041600 [37, 47] := branch (takeCase row_4_1_3_3_1 (takeCase row_4_1_3_3_2 (capEnd (by decide))))

private lemma row_4_1_3_4_1 : certified 4030565026858293 3901170054911040 [47] := branch (takeCase (fun _ => quick 53982892136112473 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_4 : certified 108934189915089 102662369866080 [37, 47] := branch (takeCase row_4_1_3_4_1 (capEnd (by decide)))

private lemma row_4_1_3 : certified 389271729 350909280 [23, 37, 47] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (takeCase row_4_1_3_4 (capEnd (by decide))))))

private lemma row_4_1_4_1_1 : certified 5631594103443 5440558785408 [47] := branch (takeCase (fun _ => quick 47142665299199 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_1_2 : certified 208368981827391 201443847659712 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_1_3 : certified 7709652327613467 7453565536008960 [47] := branch (takeCase (fun _ => quick 58330645667050007 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_1 : certified 152205246039 143172599616 [37, 47] := branch (takeCase row_4_1_4_1_1 (takeCase row_4_1_4_1_2 (takeCase row_4_1_4_1_3 (capEnd (by decide)))))

private lemma row_4_1_4_2_1 : certified 129526664379189 125359542013776 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2_2 : certified 4792486582029993 4641601989825864 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 3500720658897 3298935316152 [37, 47] := branch (takeCase row_4_1_4_2_1 (takeCase row_4_1_4_2_2 (capEnd (by decide))))

private lemma row_4_1_4_3_1 : certified 2979113280721347 2883496156266240 [47] := branch (takeCase (fun _ => quick 21843449263304207 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_3 : certified 80516575154631 75881477796480 [37, 47] := branch (takeCase row_4_1_4_3_1 (capEnd (by decide)))

private lemma row_4_1_4 : certified 6617619393 5965524984 [23, 37, 47] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase row_4_1_4_3 (capEnd (by decide)))))

private lemma row_4_1_5_1_1 : certified 95737099758531 92489560660224 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_1_5_1_2 : certified 3542272691065647 3424547680235136 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5_1 : certified 2587489182663 2433935806848 [37, 47] := branch (takeCase row_4_1_5_1_1 (takeCase row_4_1_5_1_2 (capEnd (by decide))))

private lemma row_4_1_5_2_1 : certified 2201953294446213 2131113626879328 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5_2 : certified 59512251201249 56081937549456 [37, 47] := branch (takeCase row_4_1_5_2_1 (capEnd (by decide)))

private lemma row_4_1_5 : certified 112499529681 101413991952 [23, 37, 47] := branch (takeCase row_4_1_5_1 (takeCase row_4_1_5_2 (capEnd (by decide))))

private lemma row_4_1_6_1_1 : certified 1627530695895027 1572322592532096 [47] := branch (takeCase (fun _ => quick 10470096727286303 (by decide)) (capEnd (by decide)))

private lemma row_4_1_6_1 : certified 43987316105271 41376910329792 [37, 47] := branch (takeCase row_4_1_6_1_1 (capEnd (by decide)))

private lemma row_4_1_6 : certified 1912492004577 1724037930408 [23, 37, 47] := branch (takeCase row_4_1_6_1 (capEnd (by decide)))

private lemma row_4_1 : certified 79233 67224 [17, 23, 37, 47] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (capEnd (by decide))))))))

private lemma row_4_2_1_1_1 : certified 12608901921 12231003456 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_4_2_1_1_2 : certified 466529371077 452868996384 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_1_3 : certified 17261586729849 16756474734720 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_1_4 : certified 638678709004413 619989887053152 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_1 : certified 340781133 321868512 [37, 47] := branch (takeCase row_4_2_1_1_1 (takeCase row_4_2_1_1_2 (takeCase row_4_2_1_1_3 (takeCase row_4_2_1_1_4 (capEnd (by decide))))))

private lemma row_4_2_1_2_1 : certified 290004744183 281822704632 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2_2 : certified 10730175534771 10434856458348 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (takeCase (fun _ => quick 38073 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2_3 : certified 397016494786527 386097105345840 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_2 : certified 7837966059 7416386964 [37, 47] := branch (takeCase row_4_2_1_2_1 (takeCase row_4_2_1_2_2 (takeCase row_4_2_1_2_3 (capEnd (by decide)))))

private lemma row_4_2_1_3_1 : certified 6670109116209 6482431831680 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3_2 : certified 246794037299733 240020568083520 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_3 : certified 180273219357 170590311360 [37, 47] := branch (takeCase row_4_2_1_3_1 (takeCase row_4_2_1_3_2 (capEnd (by decide))))

private lemma row_4_2_1_4_1 : certified 153412509672807 149096441753784 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_4_2 : certified 5676262857893859 5520491935462476 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_4 : certified 4146284045211 3923590572468 [37, 47] := branch (takeCase row_4_2_1_4_1 (takeCase row_4_2_1_4_2 (capEnd (by decide))))

private lemma row_4_2_1_5_1 : certified 3528487722474561 3429218669962176 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_5 : certified 95364533039853 90242596577952 [37, 47] := branch (takeCase row_4_2_1_5_1 (capEnd (by decide)))

private lemma row_4_2_1 : certified 14816571 13411188 [23, 37, 47] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (takeCase row_4_2_1_5 (capEnd (by decide)))))))

private lemma row_4_2_2_1_1 : certified 214351332657 208606558944 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_1_2 : certified 7930999308309 7723932327216 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_1_3 : certified 293446974407433 285790985753280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_1 : certified 5793279261 5489646288 [37, 47] := branch (takeCase row_4_2_2_1_1 (takeCase row_4_2_2_1_2 (takeCase row_4_2_2_1_3 (capEnd (by decide)))))

private lemma row_4_2_2_2_1 : certified 4930080651111 4806642795668 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 1813 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2_2 : certified 182412984091107 177972274039602 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (takeCase (fun _ => quick 38073 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2_3 : certified 6749280411370959 6585100630065160 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_2 : certified 133245423003 126490599886 [37, 47] := branch (takeCase row_4_2_2_2_1 (takeCase row_4_2_2_2_2 (takeCase row_4_2_2_2_3 (capEnd (by decide)))))

private lemma row_4_2_2_3_1 : certified 113391854975553 110561476240320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_3_2 : certified 4195498634095461 4093684133424480 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_3 : certified 3064644729069 2909512532640 [37, 47] := branch (takeCase row_4_2_2_3_1 (takeCase row_4_2_2_3_2 (capEnd (by decide))))

private lemma row_4_2_2_4_1 : certified 2608012664437719 2542922645467316 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_4 : certified 70486828768587 66919016985982 [37, 47] := branch (takeCase row_4_2_2_4_1 (capEnd (by decide)))

private lemma row_4_2_2 : certified 251881707 228735262 [23, 37, 47] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase row_4_2_2_4 (capEnd (by decide))))))

private lemma row_4_2_3_1_1 : certified 3643972655169 3546991002240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_3_1_2 : certified 134826988241253 131332008951360 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_1_3 : certified 4988598564926361 4859377673068800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_1 : certified 98485747437 93341868480 [37, 47] := branch (takeCase row_4_2_3_1_1 (takeCase row_4_2_3_1_2 (takeCase row_4_2_3_1_3 (capEnd (by decide)))))

private lemma row_4_2_3_2_1 : certified 83811371068887 81728584343280 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2_2 : certified 3101020729548819 3026108372920920 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 2265172191051 2150752219560 [37, 47] := branch (takeCase row_4_2_3_2_1 (takeCase row_4_2_3_2_2 (capEnd (by decide))))

private lemma row_4_2_3_3_1 : certified 1927661534584401 1879905231187200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_3 : certified 52098960394173 49471190294400 [37, 47] := branch (takeCase row_4_2_3_3_1 (capEnd (by decide)))

private lemma row_4_2_3 : certified 4281989019 3889244520 [23, 37, 47] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase row_4_2_3_3 (capEnd (by decide)))))

private lemma row_4_2_4_1_1 : certified 61947535137873 60299526538272 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_2_4_1_2 : certified 2292058800101301 2232669311561808 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4_1 : certified 1674257706429 1586829645744 [37, 47] := branch (takeCase row_4_2_4_1_1 (takeCase row_4_2_4_1_2 (capEnd (by decide))))

private lemma row_4_2_4_2_1 : certified 1424793308171079 1389401590652684 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4_2 : certified 38507927247867 36563199754018 [37, 47] := branch (takeCase row_4_2_4_2_1 (capEnd (by decide)))

private lemma row_4_2_4 : certified 72793813323 66117901906 [23, 37, 47] := branch (takeCase row_4_2_4_1 (takeCase row_4_2_4_2 (capEnd (by decide))))

private lemma row_4_2_5_1_1 : certified 1053108097343841 1025092630650816 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_2_5_1 : certified 28462381009293 26976121859232 [37, 47] := branch (takeCase row_4_2_5_1_1 (capEnd (by decide)))

private lemma row_4_2_5 : certified 1237494826491 1124005077468 [23, 37, 47] := branch (takeCase row_4_2_5_1 (capEnd (by decide)))

private lemma row_4_2 : certified 871563 745066 [17, 23, 37, 47] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (capEnd (by decide)))))))

private lemma row_4_3_1_1_1 : certified 138697921131 134633000448 [47] := branch (takeCase (fun _ => quick 357835053703 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_1_2 : certified 5131823081847 4984963990272 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_1_3 : certified 189877454028339 184447210613760 [47] := branch (takeCase (fun _ => quick 2590936335057631 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_1_4 : certified 7025465799048543 6824550335682816 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_1 : certified 3748592463 3542973696 [37, 47] := branch (takeCase row_4_3_1_1_1 (takeCase row_4_3_1_1_2 (takeCase row_4_3_1_1_3 (takeCase row_4_3_1_1_4 (capEnd (by decide))))))

private lemma row_4_3_1_2_1 : certified 3190052186013 3102168718656 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2_2 : certified 118031930882481 114861878609184 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2_3 : certified 4367181442651797 4249971144558720 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_2 : certified 86217626649 81636018912 [37, 47] := branch (takeCase row_4_3_1_2_1 (takeCase row_4_3_1_2_2 (takeCase row_4_3_1_2_3 (capEnd (by decide)))))

private lemma row_4_3_1_3_1 : certified 73371200278299 71355490237440 [47] := branch (takeCase (fun _ => quick 340719388375831 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3_2 : certified 2714734410297063 2642030914844160 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_3 : certified 1983005412927 1877776058880 [37, 47] := branch (takeCase row_4_3_1_3_1 (takeCase row_4_3_1_3_2 (capEnd (by decide))))

private lemma row_4_3_1_4_1 : certified 1687537606400877 1641181885169472 [47] := branch (takeCase (fun _ => quick 22899009357527297 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_4 : certified 45609124497321 43188996978144 [37, 47] := branch (takeCase row_4_3_1_4_1 (capEnd (by decide)))

private lemma row_4_3_1 : certified 162982281 147623904 [23, 37, 47] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase row_4_3_1_4 (capEnd (by decide))))))

private lemma row_4_3_2_1_1 : certified 2357864659227 2296240618752 [47] := branch (takeCase (fun _ => quick 34106956998935 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_2_1_2 : certified 87240992391399 85021330278528 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_1_3 : certified 3227916718481763 3145849647690240 [47] := branch (takeCase (fun _ => quick 12805727775278063 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_1 : certified 63726071871 60427384704 [37, 47] := branch (takeCase row_4_3_2_1_1 (takeCase row_4_3_2_1_2 (takeCase row_4_3_2_1_3 (capEnd (by decide)))))

private lemma row_4_3_2_2_1 : certified 54230887162221 52909210923744 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2_2 : certified 2006542825002177 1959033151834416 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 1465699653033 1392347655888 [37, 47] := branch (takeCase row_4_3_2_2_1 (takeCase row_4_3_2_2_2 (capEnd (by decide))))

private lemma row_4_3_2_3_1 : certified 1247310404731083 1217007527938560 [47] := branch (takeCase (fun _ => quick 8761789434679463 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_3 : certified 33711092019759 32026513893120 [37, 47] := branch (takeCase row_4_3_2_3_1 (capEnd (by decide)))

private lemma row_4_3_2 : certified 2770698777 2517807696 [23, 37, 47] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase row_4_3_2_3 (capEnd (by decide)))))

private lemma row_4_3_3_1_1 : certified 40083699206859 39043570129920 [47] := branch (takeCase (fun _ => quick 139997197459111 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_4_3_3_1_2 : certified 1483096870653783 1445639557178880 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3_1 : certified 1083343221807 1027462371840 [37, 47] := branch (takeCase row_4_3_3_1_1 (takeCase row_4_3_3_1_2 (capEnd (by decide))))

private lemma row_4_3_3_2_1 : certified 921925081757757 899628928410240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3_2 : certified 24916894101561 23674445484480 [37, 47] := branch (takeCase row_4_3_3_2_1 (capEnd (by decide)))

private lemma row_4_3_3 : certified 47101879209 42810932160 [23, 37, 47] := branch (takeCase row_4_3_3_1 (takeCase row_4_3_3_2 (capEnd (by decide))))

private lemma row_4_3_4_1_1 : certified 681422886516603 663748171819776 [47] := branch (takeCase (fun _ => quick 9967853010037559 (by decide)) (capEnd (by decide)))

private lemma row_4_3_4_1 : certified 18416834770719 17467057153152 [37, 47] := branch (takeCase row_4_3_4_1_1 (capEnd (by decide)))

private lemma row_4_3_4 : certified 800731946553 727794048048 [23, 37, 47] := branch (takeCase row_4_3_4_1 (capEnd (by decide)))

private lemma row_4_3 : certified 9587193 8201328 [17, 23, 37, 47] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (capEnd (by decide))))))

private lemma row_4_4_1_1_1 : certified 1525677132441 1481054967360 [47] := branch (takeCase (fun _ => quick 3898029164789 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_4_4_1_1_2 : certified 56450053900317 54838008923040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_1_3 : certified 2088651994311729 2029045305283200 [47] := branch (takeCase (fun _ => quick 27305939572093181 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_1 : certified 41234517093 38975130720 [37, 47] := branch (takeCase row_4_4_1_1_1 (takeCase row_4_4_1_1_2 (takeCase row_4_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_4_1_2_1 : certified 35090574046143 34125974872920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2_2 : certified 1298351239707291 1263559122268380 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 948393893139 898051970340 [37, 47] := branch (takeCase row_4_4_1_2_1 (takeCase row_4_4_1_2_2 (capEnd (by decide))))

private lemma row_4_4_1_3_1 : certified 807083203061289 784959132700800 [47] := branch (takeCase (fun _ => quick 8405904219339941 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_3 : certified 21813059542197 20656819281600 [37, 47] := branch (takeCase row_4_4_1_3_1 (capEnd (by decide)))

private lemma row_4_4_1 : certified 1792805091 1623963780 [23, 37, 47] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase row_4_4_1_3 (capEnd (by decide)))))

private lemma row_4_4_2_1_1 : certified 25936511251497 25260215276640 [47] := branch (takeCase (fun _ => quick 118868574787237 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_4_4_2_1_2 : certified 959650916305389 935292707742960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_1 : certified 700986790581 664742507280 [37, 47] := branch (takeCase row_4_4_2_1_1 (takeCase row_4_4_2_1_2 (capEnd (by decide))))

private lemma row_4_4_2_2_1 : certified 596539758784431 582037460332580 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_2 : certified 16122696183363 15316775271910 [37, 47] := branch (takeCase row_4_4_2_2_1 (capEnd (by decide)))

private lemma row_4_4_2 : certified 30477686547 27697604470 [23, 37, 47] := branch (takeCase row_4_4_2_1 (takeCase row_4_4_2_2 (capEnd (by decide))))

private lemma row_4_4_3_1_1 : certified 440920691275449 429505940534400 [47] := branch (takeCase (fun _ => quick 6459668039055701 (by decide)) (capEnd (by decide)))

private lemma row_4_4_3_1 : certified 11916775439877 11302787908800 [37, 47] := branch (takeCase row_4_4_3_1_1 (capEnd (by decide)))

private lemma row_4_4_3 : certified 518120671299 470949496200 [23, 37, 47] := branch (takeCase row_4_4_3_1 (capEnd (by decide)))

private lemma row_4_4_4_1_1 : certified 7495651751682633 7301683269916320 [47] := branch (takeCase (fun _ => quick 74746751214357253 (by decide)) (capEnd (by decide)))

private lemma row_4_4_4_1 : certified 202585182477909 192149559734640 [37, 47] := branch (takeCase row_4_4_4_1_1 (capEnd (by decide)))

private lemma row_4_4_4 : certified 8808051412083 8006231655610 [23, 37, 47] := branch (takeCase row_4_4_4_1 (capEnd (by decide)))

private lemma row_4_4 : certified 105459123 90220210 [17, 23, 37, 47] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1_1 : certified 16782448456851 16291696603392 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_4_5_1_1_2 : certified 620950592903487 603221503183488 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_1 : certified 453579688023 428728857984 [37, 47] := branch (takeCase row_4_5_1_1_1 (takeCase row_4_5_1_1_2 (capEnd (by decide))))

private lemma row_4_5_1_2_1 : certified 385996314507573 375387842569824 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_2 : certified 10432332824529 9878627436048 [37, 47] := branch (takeCase row_4_5_1_2_1 (capEnd (by decide)))

private lemma row_4_5_1 : certified 19720856001 17863702416 [23, 37, 47] := branch (takeCase row_4_5_1_1 (takeCase row_4_5_1_2 (capEnd (by decide))))

private lemma row_4_5_2_1_1 : certified 285301623766467 277863936513408 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_4_5_2_1 : certified 7710854696391 7312208855616 [37, 47] := branch (takeCase row_4_5_2_1_1 (capEnd (by decide)))

private lemma row_4_5_2_2_1 : certified 6561937346628741 6402448203829776 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_4_5_2_2 : certified 177349658016993 168485479048152 [37, 47] := branch (takeCase row_4_5_2_2_1 (capEnd (by decide)))

private lemma row_4_5_2 : certified 335254552017 304675368984 [23, 37, 47] := branch (takeCase row_4_5_2_1 (takeCase row_4_5_2_2 (capEnd (by decide))))

private lemma row_4_5_3_1_1 : certified 4850127604029939 4724592014983680 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_4_5_3_1 : certified 131084529838647 124331368815360 [37, 47] := branch (takeCase row_4_5_3_1_1 (capEnd (by decide)))

private lemma row_4_5_3 : certified 5699327384289 5180473700640 [23, 37, 47] := branch (takeCase row_4_5_3_1 (capEnd (by decide)))

private lemma row_4_5 : certified 1160050353 992427912 [17, 23, 37, 47] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1_1_1 : certified 184606933025361 179208754599744 [47] := branch (takeCase (fun _ => quick 231520207031645 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_4_6_1_1_2 : certified 6830456521938357 6635439940048416 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_6_1_1 : certified 4989376568253 4716019857888 [37, 47] := branch (takeCase row_4_6_1_1_1 (takeCase row_4_6_1_1_2 (capEnd (by decide))))

private lemma row_4_6_1_2_1 : certified 4245959459583303 4129268387235768 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_6_1_2 : certified 114755661069819 108664957558836 [37, 47] := branch (takeCase row_4_6_1_2_1 (capEnd (by decide)))

private lemma row_4_6_1 : certified 216929416011 196500827412 [23, 37, 47] := branch (takeCase row_4_6_1_1 (takeCase row_4_6_1_2 (capEnd (by decide))))

private lemma row_4_6_2_1_1 : certified 3138317861431137 3056504870117856 [47] := branch (takeCase (fun _ => quick 37654485095952013 (by decide)) (capEnd (by decide)))

private lemma row_4_6_2_1 : certified 84819401660301 80434338687312 [37, 47] := branch (takeCase row_4_6_2_1_1 (capEnd (by decide)))

private lemma row_4_6_2 : certified 3687800072187 3351430778638 [23, 37, 47] := branch (takeCase row_4_6_2_1 (capEnd (by decide)))

private lemma row_4_6 : certified 12760553883 10916712634 [17, 23, 37, 47] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1_1_1 : certified 2030676263278971 1971296392559616 [47] := branch (takeCase (fun _ => quick 28809662575223095 (by decide)) (capEnd (by decide)))

private lemma row_4_7_1_1 : certified 54883142250783 51876220856832 [37, 47] := branch (takeCase row_4_7_1_1_1 (capEnd (by decide)))

private lemma row_4_7_1 : certified 2386223576121 2161509202368 [23, 37, 47] := branch (takeCase row_4_7_1_1 (capEnd (by decide)))

private lemma row_4_7 : certified 140366092713 120083844576 [17, 23, 37, 47] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4 : certified 7203 5602 [11, 17, 23, 37, 47] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (capEnd (by decide)))))))))

private lemma row_5_1_1_1_1 : certified 8023846677 7725238272 [47] := branch (takeCase (fun _ => quick 40105387513 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_1_1_2 : certified 296882327049 286037111808 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_1_3 : certified 10984646100813 10583576432640 [47] := branch (takeCase (fun _ => quick 138302402523553 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_1_4 : certified 406431905730081 391592531303424 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_1 : certified 216860721 203295744 [37, 47] := branch (takeCase row_5_1_1_1_1 (takeCase row_5_1_1_1_2 (takeCase row_5_1_1_1_3 (takeCase row_5_1_1_1_4 (capEnd (by decide))))))

private lemma row_5_1_1_2_1 : certified 184548473571 178002365184 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2_2 : certified 6828293522127 6590771784576 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2_3 : certified 252646860318699 243863240302080 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_2 : certified 4987796583 4684272768 [37, 47] := branch (takeCase row_5_1_1_2_1 (takeCase row_5_1_1_2_2 (takeCase row_5_1_1_2_3 (capEnd (by decide)))))

private lemma row_5_1_1_3_1 : certified 4244614892133 4094376284160 [47] := branch (takeCase (fun _ => quick 31297542454633 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3_2 : certified 157050751008921 151599669258240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3_3 : certified 5810877787330077 5609295509299200 [47] := branch (takeCase (fun _ => quick 59424502251873937 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_3 : certified 114719321409 107746744320 [37, 47] := branch (takeCase row_5_1_1_3_1 (takeCase row_5_1_1_3_2 (takeCase row_5_1_1_3_3 (capEnd (by decide)))))

private lemma row_5_1_1_4_1 : certified 97626142519059 94170976420608 [47] := branch (takeCase (fun _ => quick 1211019324776063 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_4_2 : certified 3612167273205183 3486804311152512 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_4 : certified 2638544392407 2478183590016 [37, 47] := branch (takeCase row_5_1_1_4_1 (takeCase row_5_1_1_4_2 (capEnd (by decide))))

private lemma row_5_1_1_5_1 : certified 2245401277938357 2165932779558912 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_5 : certified 60686521025361 56998231041024 [37, 47] := branch (takeCase row_5_1_1_5_1 (capEnd (by decide)))

private lemma row_5_1_1 : certified 9428727 8470656 [23, 37, 47] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase row_5_1_1_5 (capEnd (by decide)))))))

private lemma row_5_1_2_1_1 : certified 136405393509 131758230528 [47] := branch (takeCase (fun _ => quick 705608281961 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_1_2 : certified 5046999559833 4878521851392 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_1_3 : certified 186738983713821 180508775823360 [47] := branch (takeCase (fun _ => quick 1672731404560529 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_1_4 : certified 6909342397411377 6678828172786176 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_1 : certified 3686632257 3467321856 [37, 47] := branch (takeCase row_5_1_2_1_1 (takeCase row_5_1_2_1_2 (takeCase row_5_1_2_1_3 (takeCase row_5_1_2_1_4 (capEnd (by decide))))))

private lemma row_5_1_2_2_1 : certified 3137324050707 3035929228416 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_2_2 : certified 116080989876159 112409274325824 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2_3 : certified 4294996625417883 4159223042929920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_2 : certified 84792541911 79892874432 [37, 47] := branch (takeCase row_5_1_2_2_1 (takeCase row_5_1_2_2_2 (takeCase row_5_1_2_2_3 (capEnd (by decide)))))

private lemma row_5_1_2_3_1 : certified 72158453166261 69831862179840 [47] := branch (takeCase (fun _ => quick 808085271707609 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3_2 : certified 2669862767151657 2585616581237760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 1950228463953 1837680583680 [37, 47] := branch (takeCase row_5_1_2_3_1 (takeCase row_5_1_2_3_2 (capEnd (by decide))))

private lemma row_5_1_2_4_1 : certified 1659644422824003 1606138320062592 [47] := branch (takeCase (fun _ => quick 6876166596269455 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_4 : certified 44855254670919 42266797896384 [37, 47] := branch (takeCase row_5_1_2_4_1 (capEnd (by decide)))

private lemma row_5_1_2 : certified 160288359 144471744 [23, 37, 47] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase row_5_1_2_4 (capEnd (by decide))))))

private lemma row_5_1_3_1_1 : certified 2318891689653 2240319098880 [47] := branch (takeCase (fun _ => quick 1457295135193 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_3_1_2 : certified 85798992517161 82950762424320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_1_3 : certified 3174562723134957 3069237165465600 [47] := branch (takeCase (fun _ => quick 40511332943945857 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_1 : certified 62672748369 58955765760 [37, 47] := branch (takeCase row_5_1_3_1_1 (takeCase row_5_1_3_1_2 (takeCase row_5_1_3_1_3 (capEnd (by decide)))))

private lemma row_5_1_3_2_1 : certified 53334508862019 51620685903360 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2_2 : certified 1973376827894703 1911323817527040 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 1441473212487 1358439102720 [37, 47] := branch (takeCase row_5_1_3_2_1 (takeCase row_5_1_3_2_2 (capEnd (by decide))))

private lemma row_5_1_3_3_1 : certified 1226693703826437 1187369122406400 [47] := branch (takeCase (fun _ => quick 15932643985115977 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_3 : certified 33153883887201 31246555852800 [37, 47] := branch (takeCase row_5_1_3_3_1 (capEnd (by decide)))

private lemma row_5_1_3 : certified 2724902103 2456490240 [23, 37, 47] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase row_5_1_3_3 (capEnd (by decide)))))

private lemma row_5_1_4_1_1 : certified 39421158724101 38085853860864 [47] := branch (takeCase (fun _ => quick 28964178656585 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_5_1_4_1_2 : certified 1458582872791737 1410178852164096 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4_1 : certified 1065436722273 1002259312128 [37, 47] := branch (takeCase row_5_1_4_1_1 (takeCase row_5_1_4_1_2 (capEnd (by decide))))

private lemma row_5_1_4_2_1 : certified 906686650654323 877561549377408 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4_2 : certified 24505044612279 23093724983616 [37, 47] := branch (takeCase row_5_1_4_2_1 (capEnd (by decide)))

private lemma row_5_1_4 : certified 46323335751 41760804672 [23, 37, 47] := branch (takeCase row_5_1_4_1 (takeCase row_5_1_4_2 (capEnd (by decide))))

private lemma row_5_1_5_1_1 : certified 670159698309717 647459944814592 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_5_1 : certified 18112424278641 17038419600384 [37, 47] := branch (takeCase row_5_1_5_1_1 (capEnd (by decide)))

private lemma row_5_1_5 : certified 787496707767 709934150016 [23, 37, 47] := branch (takeCase row_5_1_5_1 (capEnd (by decide)))

private lemma row_5_1 : certified 554631 470592 [17, 23, 37, 47] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (capEnd (by decide)))))))

private lemma row_5_2_1_1_1 : certified 88262313447 85621390848 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_1_2 : certified 3265705597539 3170244655872 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_1_3 : certified 120831107108943 117301305461760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_1_4 : certified 4470750963030891 4340150555279616 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_1 : certified 2385467931 2253194496 [37, 47] := branch (takeCase row_5_2_1_1_1 (takeCase row_5_2_1_1_2 (takeCase row_5_2_1_1_3 (takeCase row_5_2_1_1_4 (capEnd (by decide))))))

private lemma row_5_2_1_2_1 : certified 2030033209281 1972859547456 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (takeCase (fun _ => quick 2499 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2_2 : certified 75111228743397 73047720612384 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (takeCase (fun _ => quick 38073 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2_3 : certified 2779115463505689 2702817580014720 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_2 : certified 54865762413 51917356512 [37, 47] := branch (takeCase row_5_2_1_2_1 (takeCase row_5_2_1_2_2 (takeCase row_5_2_1_2_3 (capEnd (by decide)))))

private lemma row_5_2_1_3_1 : certified 46690763813463 45379337149440 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3_2 : certified 1727558261098131 1680229667612160 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 1261912535499 1194193082880 [37, 47] := branch (takeCase row_5_2_1_3_1 (takeCase row_5_2_1_3_2 (capEnd (by decide))))

private lemma row_5_2_1_4_1 : certified 1073887567709649 1043728321995072 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_4 : certified 29023988316477 27466534789344 [37, 47] := branch (takeCase row_5_2_1_4_1 (capEnd (by decide)))

private lemma row_5_2_1 : certified 103715997 93883104 [23, 37, 47] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase row_5_2_1_4 (capEnd (by decide))))))

private lemma row_5_2_2_1_1 : certified 1500459328599 1460320388352 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_2_1_2 : certified 55516995158163 54070283852928 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_1_3 : certified 2054128820852031 2000638932042240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_1 : certified 40552954827 38429483904 [37, 47] := branch (takeCase row_5_2_2_1_1 (takeCase row_5_2_2_1_2 (takeCase row_5_2_2_1_3 (capEnd (by decide)))))

private lemma row_5_2_2_2_1 : certified 34510564557777 33648215614944 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2_2 : certified 1276890888637749 1245869457111216 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 932717961021 885479358288 [37, 47] := branch (takeCase row_5_2_2_2_1 (takeCase row_5_2_2_2_2 (capEnd (by decide))))

private lemma row_5_2_2_3_1 : certified 793742984828871 773969805826560 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_3 : certified 21452513103483 20367626469120 [37, 47] := branch (takeCase row_5_2_2_3_1 (capEnd (by decide)))

private lemma row_5_2_2 : certified 1763171949 1601228496 [23, 37, 47] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase row_5_2_2_3 (capEnd (by decide)))))

private lemma row_5_2_3_1_1 : certified 25507808586183 24830203345920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_5_2_3_1_2 : certified 943788917688771 919370950202880 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_1 : certified 689400232059 653426403840 [37, 47] := branch (takeCase row_5_2_3_1_1 (takeCase row_5_2_3_1_2 (capEnd (by decide))))

private lemma row_5_2_3_2_1 : certified 586679597482209 572129268762240 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_2 : certified 15856205337357 15056033388480 [37, 47] := branch (takeCase row_5_2_3_2_1 (capEnd (by decide)))

private lemma row_5_2_3 : certified 29973923133 27226100160 [23, 37, 47] := branch (takeCase row_5_2_3_1 (takeCase row_5_2_3_2 (capEnd (by decide))))

private lemma row_5_2_4_1_1 : certified 433632745965111 422118213624576 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_2_4_1 : certified 11719803945003 11108374042752 [37, 47] := branch (takeCase row_5_2_4_1_1 (capEnd (by decide)))

private lemma row_5_2_4 : certified 509556693261 462848918448 [23, 37, 47] := branch (takeCase row_5_2_4_1 (capEnd (by decide)))

private lemma row_5_2_5_1_1 : certified 7371756681406887 7176014388361728 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_2_5_1 : certified 199236667065051 188842483904256 [37, 47] := branch (takeCase row_5_2_5_1_1 (capEnd (by decide)))

private lemma row_5_2_5 : certified 8662463785437 7868436829344 [23, 37, 47] := branch (takeCase row_5_2_5_1 (capEnd (by decide)))

private lemma row_5_2 : certified 6100941 5215728 [17, 23, 37, 47] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1_1 : certified 970885447917 942479069184 [47] := branch (takeCase (fun _ => quick 9474921197953 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_5_3_1_1_2 : certified 35922761572929 34896527640576 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_1_3 : certified 1329142178198373 1291196324782080 [47] := branch (takeCase (fun _ => quick 12075866626244713 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_1 : certified 26240147241 24802080768 [37, 47] := branch (takeCase row_5_3_1_1_1 (takeCase row_5_3_1_1_2 (takeCase row_5_3_1_1_3 (capEnd (by decide)))))

private lemma row_5_3_1_2_1 : certified 22330365302091 21716288552448 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2_2 : certified 826223516177367 804074157718272 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 603523386543 571481277696 [37, 47] := branch (takeCase row_5_3_1_2_1 (takeCase row_5_3_1_2_2 (capEnd (by decide))))

private lemma row_5_3_1_3_1 : certified 513598401948093 499513906667520 [47] := branch (takeCase (fun _ => quick 477236575570033 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_3 : certified 13881037890489 13145102807040 [37, 47] := branch (takeCase row_5_3_1_3_1 (capEnd (by decide)))

private lemma row_5_3_1 : certified 1140875967 1033420032 [23, 37, 47] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase row_5_3_1_3 (capEnd (by decide)))))

private lemma row_5_3_2_1_1 : certified 16505052614589 16074504124416 [47] := branch (takeCase (fun _ => quick 186096365062769 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_5_3_2_1_2 : certified 610686946739793 595179665869824 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_1 : certified 446082503097 423013266432 [37, 47] := branch (takeCase row_5_3_2_1_1 (takeCase row_5_3_2_1_2 (capEnd (by decide))))

private lemma row_5_3_2_2_1 : certified 379616210135547 370383365866752 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_2 : certified 10259897571231 9746930680704 [37, 47] := branch (takeCase row_5_3_2_2_1 (capEnd (by decide)))

private lemma row_5_3_2_3_1 : certified 8731172833117581 8519487185940480 [47] := branch (takeCase (fun _ => quick 63130064818627169 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_3 : certified 235977644138313 224197031208960 [37, 47] := branch (takeCase row_5_3_2_3_1 (capEnd (by decide)))

private lemma row_5_3_2 : certified 19394891439 17625552768 [23, 37, 47] := branch (takeCase row_5_3_2_1 (takeCase row_5_3_2_2 (takeCase row_5_3_2_3 (capEnd (by decide)))))

private lemma row_5_3_3_1_1 : certified 280585894448013 273318930063360 [47] := branch (takeCase (fun _ => quick 1480918513222753 (by decide)) (capEnd (by decide)))

private lemma row_5_3_3_1 : certified 7583402552649 7192603422720 [37, 47] := branch (takeCase row_5_3_3_1_1 (capEnd (by decide)))

private lemma row_5_3_3_2_1 : certified 6453475572304299 6297723680209920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_3_3_2 : certified 174418258710927 165729570531840 [37, 47] := branch (takeCase row_5_3_3_2_1 (capEnd (by decide)))

private lemma row_5_3_3 : certified 329713154463 299691809280 [23, 37, 47] := branch (takeCase row_5_3_3_1 (takeCase row_5_3_3_2 (capEnd (by decide))))

private lemma row_5_3_4_1_1 : certified 4769960205616221 4646474171025408 [47] := branch (takeCase (fun _ => quick 61557051504463697 (by decide)) (capEnd (by decide)))

private lemma row_5_3_4_1 : certified 128917843395033 122275636079616 [37, 47] := branch (takeCase row_5_3_4_1_1 (capEnd (by decide)))

private lemma row_5_3_4 : certified 5605123625871 5094818169984 [23, 37, 47] := branch (takeCase row_5_3_4_1 (capEnd (by decide)))

private lemma row_5_3 : certified 67110351 57412224 [17, 23, 37, 47] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1_1 : certified 10679739927087 10367913530880 [47] := branch (takeCase (fun _ => quick 94317075320867 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_5_4_1_1_2 : certified 395150377302219 383885640472320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_1 : certified 288641619651 272839829760 [37, 47] := branch (takeCase row_5_4_1_1_1 (takeCase row_5_4_1_1_2 (capEnd (by decide))))

private lemma row_5_4_1_2_1 : certified 245634018323001 238894007607360 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_2 : certified 6638757251973 6286684410720 [37, 47] := branch (takeCase row_5_4_1_2_1 (capEnd (by decide)))

private lemma row_5_4_1_3_1 : certified 5649582421429023 5494994171366400 [47] := branch (takeCase (fun _ => quick 23551060470725363 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_3 : certified 152691416795379 144605109772800 [37, 47] := branch (takeCase row_5_4_1_3_1 (capEnd (by decide)))

private lemma row_5_4_1 : certified 12549635637 11368326240 [23, 37, 47] := branch (takeCase row_5_4_1_1 (takeCase row_5_4_1_2 (takeCase row_5_4_1_3 (capEnd (by decide)))))

private lemma row_5_4_2_1_1 : certified 181555578760479 176830525221120 [47] := branch (takeCase (fun _ => quick 1571712883683571 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_5_4_2_1_2 : certified 6717556414137723 6547382868055680 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_4_2_1 : certified 4906907534067 4653434874240 [37, 47] := branch (takeCase row_5_4_2_1_1 (takeCase row_5_4_2_1_2 (capEnd (by decide))))

private lemma row_5_4_2_2_1 : certified 4175778311491017 4074470018636640 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_4_2_2 : certified 112858873283541 107222895227280 [37, 47] := branch (takeCase row_5_4_2_2_1 (capEnd (by decide)))

private lemma row_5_4_2 : certified 213343805829 193893119760 [23, 37, 47] := branch (takeCase row_5_4_2_1 (takeCase row_5_4_2_2 (capEnd (by decide))))

private lemma row_5_4_3_1_1 : certified 3086444838928143 3006694923955200 [47] := branch (takeCase (fun _ => quick 12480280736642243 (by decide)) (capEnd (by decide)))

private lemma row_5_4_3_1 : certified 83417428079139 79123550630400 [37, 47] := branch (takeCase row_5_4_3_1_1 (capEnd (by decide)))

private lemma row_5_4_3 : certified 3626844699093 3296814609600 [23, 37, 47] := branch (takeCase row_5_4_3_1 (capEnd (by decide)))

private lemma row_5_4 : certified 738213861 631573680 [17, 23, 37, 47] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1_1_1 : certified 117477139197957 114047692609536 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_5_5_1_1_2 : certified 4346654150324409 4222765881621504 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_5_5_1_1 : certified 3175057816161 3001255068672 [37, 47] := branch (takeCase row_5_5_1_1_1 (takeCase row_5_5_1_1_2 (capEnd (by decide))))

private lemma row_5_5_1_2_1 : certified 2701974201553011 2627848917211392 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_5_5_1_2 : certified 73026329771703 69153918873984 [37, 47] := branch (takeCase row_5_5_1_2_1 (capEnd (by decide)))

private lemma row_5_5_1 : certified 138045992007 125052294528 [23, 37, 47] := branch (takeCase row_5_5_1_1 (takeCase row_5_5_1_2 (capEnd (by decide))))

private lemma row_5_5_2_1_1 : certified 1997111366365269 1945146757284864 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_5_5_2_1 : certified 53975982874737 51188072560128 [37, 47] := branch (takeCase row_5_5_2_1_1 (capEnd (by decide)))

private lemma row_5_5_2 : certified 2346781864119 2132836356672 [23, 37, 47] := branch (takeCase row_5_5_2_1 (capEnd (by decide)))

private lemma row_5_5 : certified 8120352471 6947349696 [17, 23, 37, 47] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1_1_1 : certified 1292248531177527 1254525262474752 [47] := branch (takeCase (fun _ => quick 8181602335934075 (by decide)) (capEnd (by decide)))

private lemma row_5_6_1_1 : certified 34925635977771 33013822696704 [37, 47] := branch (takeCase row_5_6_1_1_1 (capEnd (by decide)))

private lemma row_5_6_1 : certified 1518505912077 1375575945696 [23, 37, 47] := branch (takeCase row_5_6_1_1 (capEnd (by decide)))

private lemma row_5_6 : certified 89323877181 76420885872 [17, 23, 37, 47] := branch (takeCase row_5_6_1 (capEnd (by decide)))

private lemma row_5 : certified 50421 39216 [11, 17, 23, 37, 47] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (capEnd (by decide))))))))

private lemma row_6_1_1_1_1 : certified 56166926739 54077061888 [47] := branch (takeCase (fun _ => quick 89558329855 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_6_1_1_1_2 : certified 2078176289343 2002274370432 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_1_3 : certified 76892522705691 74085574786560 [47] := branch (takeCase (fun _ => quick 339768022812439 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_1_4 : certified 2845023340110567 2741167690183296 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_1 : certified 1518025047 1423080576 [37, 47] := branch (takeCase row_6_1_1_1_1 (takeCase row_6_1_1_1_2 (takeCase row_6_1_1_1_3 (takeCase row_6_1_1_1_4 (capEnd (by decide))))))

private lemma row_6_1_1_2_1 : certified 1291839314997 1246025634336 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2_2 : certified 47798054654889 46135738618704 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2_3 : certified 1768528022230893 1707055119040320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_2 : certified 34914576081 32790148272 [37, 47] := branch (takeCase row_6_1_1_2_1 (takeCase row_6_1_1_2_2 (takeCase row_6_1_1_2_3 (capEnd (by decide)))))

private lemma row_6_1_1_3_1 : certified 29712304244931 28660842800640 [47] := branch (takeCase (fun _ => quick 253374409333519 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3_2 : certified 1099355257062447 1061205416328960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 803035249863 754232705280 [37, 47] := branch (takeCase row_6_1_1_3_1 (takeCase row_6_1_1_3_2 (capEnd (by decide))))

private lemma row_6_1_1_4_1 : certified 683382997633413 659201637625632 [47] := branch (takeCase (fun _ => quick 2818144021664201 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_4 : certified 18469810746849 17347411516464 [37, 47] := branch (takeCase row_6_1_1_4_1 (capEnd (by decide)))

private lemma row_6_1_1 : certified 66001089 59295024 [23, 37, 47] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase row_6_1_1_4 (capEnd (by decide))))))

private lemma row_6_1_2_1_1 : certified 954837754563 922314333312 [47] := branch (takeCase (fun _ => quick 8629322451215 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_2_1_2 : certified 35328996918831 34149901762368 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_1_3 : certified 1307172885996747 1263570636637440 [47] := branch (takeCase (fun _ => quick 11377837610450087 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_1 : certified 25806425799 24271429824 [37, 47] := branch (takeCase row_6_1_2_1_1 (takeCase row_6_1_2_1_2 (takeCase row_6_1_2_1_3 (capEnd (by decide)))))

private lemma row_6_1_2_2_1 : certified 21961268354949 21251659430064 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2_2 : certified 812566929133113 786870653107896 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 593547793377 559254195528 [37, 47] := branch (takeCase row_6_1_2_2_1 (takeCase row_6_1_2_2_2 (capEnd (by decide))))

private lemma row_6_1_2_3_1 : certified 505109172163827 488826596655360 [47] := branch (takeCase (fun _ => quick 5105669500877087 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_3 : certified 13651599247671 12863857806720 [37, 47] := branch (takeCase row_6_1_2_3_1 (capEnd (by decide)))

private lemma row_6_1_2 : certified 1122018513 1011309576 [23, 37, 47] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase row_6_1_2_3 (capEnd (by decide)))))

private lemma row_6_1_3_1_1 : certified 16232241827571 15682347947520 [47] := branch (takeCase (fun _ => quick 89852809897759 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_6_1_3_1_2 : certified 600592947620127 580659567425280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_1 : certified 438709238583 412693367040 [37, 47] := branch (takeCase row_6_1_3_1_1 (takeCase row_6_1_3_1_2 (capEnd (by decide))))

private lemma row_6_1_3_2_1 : certified 373341562034133 361347433957440 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_2 : certified 10090312487409 9509142998880 [37, 47] := branch (takeCase row_6_1_3_2_1 (capEnd (by decide)))

private lemma row_6_1_3_3_1 : certified 8586855926785059 8311644412185600 [47] := branch (takeCase (fun _ => quick 99830261583947311 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_3 : certified 232077187210407 218727484531200 [37, 47] := branch (takeCase row_6_1_3_3_1 (capEnd (by decide)))

private lemma row_6_1_3 : certified 19074314721 17195556960 [23, 37, 47] := branch (takeCase row_6_1_3_1 (takeCase row_6_1_3_2 (takeCase row_6_1_3_3 (capEnd (by decide)))))

private lemma row_6_1_4_1_1 : certified 275948111068707 266602919389056 [47] := branch (takeCase (fun _ => quick 2662941898269743 (by decide)) (capEnd (by decide)))

private lemma row_6_1_4_1 : certified 7458057055911 7015866299712 [37, 47] := branch (takeCase row_6_1_4_1_1 (capEnd (by decide)))

private lemma row_6_1_4_2_1 : certified 6346806554580261 6142975600922832 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_4_2 : certified 171535312285953 161657252655864 [37, 47] := branch (takeCase row_6_1_4_2_1 (capEnd (by decide)))

private lemma row_6_1_4 : certified 324263350257 292327762488 [23, 37, 47] := branch (takeCase row_6_1_4_1 (takeCase row_6_1_4_2 (capEnd (by decide))))

private lemma row_6_1_5_1_1 : certified 4691117888168019 4532252633895168 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_5_1 : certified 126786969950487 119269806155136 [37, 47] := branch (takeCase row_6_1_5_1_1 (capEnd (by decide)))

private lemma row_6_1_5 : certified 5512476954369 4969575256464 [23, 37, 47] := branch (takeCase row_6_1_5_1 (capEnd (by decide)))

private lemma row_6_1 : certified 3882417 3294168 [17, 23, 37, 47] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1_1 : certified 617836194129 599354102592 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_6_2_1_1_2 : certified 22859939182773 22191874272288 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_1_3 : certified 845817749762601 821115120551040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 16698275517 15772476384 [37, 47] := branch (takeCase row_6_2_1_1_1 (takeCase row_6_2_1_1_2 (takeCase row_6_2_1_1_3 (capEnd (by decide)))))

private lemma row_6_2_1_2_1 : certified 14210232464967 13810117447224 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2_2 : certified 525778601203779 511337769690636 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 384060336891 363424143348 [37, 47] := branch (takeCase row_6_2_1_2_1 (takeCase row_6_2_1_2_2 (capEnd (by decide))))

private lemma row_6_2_1_3_1 : certified 326835346694241 317657674373760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_3 : certified 8833387748493 8359412483520 [37, 47] := branch (takeCase row_6_2_1_3_1 (capEnd (by decide)))

private lemma row_6_2_1_4_1 : certified 7517212973967543 7306151483684088 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_4 : certified 203167918215339 192267144307476 [37, 47] := branch (takeCase row_6_2_1_4_1 (capEnd (by decide)))

private lemma row_6_2_1 : certified 726011979 657186516 [23, 37, 47] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase row_6_2_1_3 (takeCase row_6_2_1_4 (capEnd (by decide))))))

private lemma row_6_2_2_1_1 : certified 10503215300193 10222317194208 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_6_2_2_1_2 : certified 388618966107141 378494744532912 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_1 : certified 283870683789 269008347216 [37, 47] := branch (takeCase row_6_2_2_1_1 (takeCase row_6_2_2_1_2 (capEnd (by decide))))

private lemma row_6_2_2_2_1 : certified 241573951904439 235539225349876 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_2 : certified 6529025727147 6198400667102 [37, 47] := branch (takeCase row_6_2_2_2_1 (capEnd (by decide)))

private lemma row_6_2_2_3_1 : certified 5556200893802097 5417828112930240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_3 : certified 150167591724381 142574424024480 [37, 47] := branch (takeCase row_6_2_2_3_1 (capEnd (by decide)))

private lemma row_6_2_2 : certified 12342203643 11208681134 [23, 37, 47] := branch (takeCase row_6_2_2_1 (takeCase row_6_2_2_2 (takeCase row_6_2_2_3 (capEnd (by decide)))))

private lemma row_6_2_3_1_1 : certified 178554660103281 173812689751680 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_6_2_3_1_2 : certified 6606522423821397 6435643538963520 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_2_3_1 : certified 4825801624413 4574018151360 [37, 47] := branch (takeCase row_6_2_3_1_1 (takeCase row_6_2_3_1_2 (capEnd (by decide))))

private lemma row_6_2_3_2_1 : certified 4106757182375463 4004934059694960 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_2_3_2 : certified 110993437361499 105393001570920 [37, 47] := branch (takeCase row_6_2_3_2_1 (capEnd (by decide)))

private lemma row_6_2_3 : certified 209817461931 190584089640 [23, 37, 47] := branch (takeCase row_6_2_3_1 (takeCase row_6_2_3_2 (capEnd (by decide))))

private lemma row_6_2_4_1_1 : certified 3035429221755777 2954849023228704 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_2_4_1 : certified 82038627615021 77759184821808 [37, 47] := branch (takeCase row_6_2_4_1_1 (capEnd (by decide)))

private lemma row_6_2_4 : certified 3566896852827 3239966034242 [23, 37, 47] := branch (takeCase row_6_2_4_1 (capEnd (by decide)))

private lemma row_6_2 : certified 42706587 36510362 [17, 23, 37, 47] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1_1 : certified 6796198135419 6597401550336 [47] := branch (takeCase (fun _ => quick 91372204191799 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_6_3_1_1_2 : certified 251459331010503 244277473192704 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_1 : certified 183681030687 173615830272 [37, 47] := branch (takeCase row_6_3_1_1_1 (takeCase row_6_3_1_1_2 (capEnd (by decide))))

private lemma row_6_3_1_2_1 : certified 156312557114637 152015127388992 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_6_3_1_2_2 : certified 5783564613241569 5628560111481888 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_2 : certified 4224663705801 4000398089184 [37, 47] := branch (takeCase row_6_3_1_2_1 (takeCase row_6_3_1_2_2 (capEnd (by decide))))

private lemma row_6_3_1_3_1 : certified 3595188813636651 3496622821678080 [47] := branch (takeCase (fun _ => quick 3435710344193479 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_3 : certified 97167265233423 92016390044160 [37, 47] := branch (takeCase row_6_3_1_3_1 (capEnd (by decide)))

private lemma row_6_3_1 : certified 7986131769 7233992928 [23, 37, 47] := branch (takeCase row_6_3_1_1 (takeCase row_6_3_1_2 (takeCase row_6_3_1_3 (capEnd (by decide)))))

private lemma row_6_3_2_1_1 : certified 115535368302123 112522348664064 [47] := branch (takeCase (fun _ => quick 171301640545223 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_6_3_2_1_2 : certified 4274808627178551 4166288015008896 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_3_2_1 : certified 3122577521679 2961114438528 [37, 47] := branch (takeCase row_6_3_2_1_1 (takeCase row_6_3_2_1_2 (capEnd (by decide))))

private lemma row_6_3_2_2_1 : certified 2657313470948829 2592702450467808 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_3_2_2 : certified 71819282998617 68229011854416 [37, 47] := branch (takeCase row_6_3_2_2_1 (capEnd (by decide)))

private lemma row_6_3_2 : certified 135764240073 123379768272 [23, 37, 47] := branch (takeCase row_6_3_2_1 (takeCase row_6_3_2_2 (capEnd (by decide))))

private lemma row_6_3_3_1_1 : certified 1964101261136091 1913246449597440 [47] := branch (takeCase (fun _ => quick 18232703332920919 (by decide)) (capEnd (by decide)))

private lemma row_6_3_3_1 : certified 53083817868543 50348590778880 [37, 47] := branch (takeCase row_6_3_3_1_1 (capEnd (by decide)))

private lemma row_6_3_3 : certified 2307992081241 2097857949120 [23, 37, 47] := branch (takeCase row_6_3_3_1 (capEnd (by decide)))

private lemma row_6_3 : certified 469772457 401888496 [17, 23, 37, 47] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1_1_1 : certified 74758179489609 72575923475520 [47] := branch (takeCase (fun _ => quick 767273211518981 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_6_4_1_1_2 : certified 2766052641115533 2687219061317280 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_4_1_1 : certified 2020491337557 1909892723040 [37, 47] := branch (takeCase row_6_4_1_1_1 (takeCase row_6_4_1_1_2 (capEnd (by decide))))

private lemma row_6_4_1_2_1 : certified 1719438128261007 1672270236748440 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_4_1_2 : certified 46471300763811 44007111493380 [37, 47] := branch (takeCase row_6_4_1_2_1 (capEnd (by decide)))

private lemma row_6_4_1 : certified 87847449459 79578863460 [23, 37, 47] := branch (takeCase row_6_4_1_1 (takeCase row_6_4_1_2 (capEnd (by decide))))

private lemma row_6_4_2_1_1 : certified 1270889051323353 1237822694832480 [47] := branch (takeCase (fun _ => quick 4769684030848693 (by decide)) (capEnd (by decide)))

private lemma row_6_4_2_1 : certified 34348352738469 32574281442960 [37, 47] := branch (takeCase row_6_4_2_1_1 (capEnd (by decide)))

private lemma row_6_4_2 : certified 1493406640803 1357261726790 [23, 37, 47] := branch (takeCase row_6_4_2_1 (capEnd (by decide)))

private lemma row_6_4 : certified 5167497027 4421047970 [17, 23, 37, 47] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (capEnd (by decide))))

private lemma row_6_5_1_1_1 : certified 822339974385699 798339664652544 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_6_5_1_1 : certified 22225404713127 21008938543488 [37, 47] := branch (takeCase row_6_5_1_1_1 (capEnd (by decide)))

private lemma row_6_5_1 : certified 966321944049 875372439312 [23, 37, 47] := branch (takeCase row_6_5_1_1 (capEnd (by decide)))

private lemma row_6_5 : certified 56842467297 48631802184 [17, 23, 37, 47] := branch (takeCase row_6_5_1 (capEnd (by decide)))

private lemma row_6 : certified 352947 274514 [11, 17, 23, 37, 47] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (capEnd (by decide)))))))

private lemma row_7_1_1_1_1 : certified 393168487173 378539827200 [47] := branch (takeCase (fun _ => quick 615741757513 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_7_1_1_1_2 : certified 14547234025401 14015935180800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_1_3 : certified 538247658939837 518599563264000 [47] := branch (takeCase (fun _ => quick 6112532173528177 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_1 : certified 10626175329 9961574400 [37, 47] := branch (takeCase row_7_1_1_1_1 (takeCase row_7_1_1_1_2 (takeCase row_7_1_1_1_3 (capEnd (by decide)))))

private lemma row_7_1_1_2_1 : certified 9042875204979 8722188518400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2_2 : certified 334586382584223 322950506457600 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_2 : certified 244402032567 229531276800 [37, 47] := branch (takeCase row_7_1_1_2_1 (takeCase row_7_1_1_2_2 (capEnd (by decide))))

private lemma row_7_1_1_3_1 : certified 207986129714517 200626108416000 [47] := branch (takeCase (fun _ => quick 1284191445351097 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_3_2 : certified 7695486799437129 7428445645824000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_3 : certified 5621246749041 5279634432000 [37, 47] := branch (takeCase row_7_1_1_3_1 (takeCase row_7_1_1_3_2 (capEnd (by decide))))

private lemma row_7_1_1_4_1 : certified 4783680983433891 4614416266060800 [47] := branch (takeCase (fun _ => quick 49368722419781039 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_4 : certified 129288675227943 121432007001600 [37, 47] := branch (takeCase row_7_1_1_4_1 (capEnd (by decide)))

private lemma row_7_1_1 : certified 462007623 415065600 [23, 37, 47] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase row_7_1_1_3 (takeCase row_7_1_1_4 (capEnd (by decide))))))

private lemma row_7_1_2_1_1 : certified 6683864281941 6456207052800 [47] := branch (takeCase (fun _ => quick 48588282645689 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_7_1_2_1_2 : certified 247302978431817 239049561139200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_1 : certified 180644980593 169900185600 [37, 47] := branch (takeCase row_7_1_2_1_1 (takeCase row_7_1_2_1_2 (capEnd (by decide))))

private lemma row_7_1_2_2_1 : certified 153728878484643 148761770841600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_7_1_2_2_2 : certified 5687968503931791 5508100304582400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_2 : certified 4154834553639 3914783443200 [37, 47] := branch (takeCase row_7_1_2_2_1 (takeCase row_7_1_2_2_2 (capEnd (by decide))))

private lemma row_7_1_2_3_1 : certified 3535764205146789 3421789737984000 [47] := branch (takeCase (fun _ => quick 24192634699315241 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_3 : certified 95561194733697 90047098368000 [37, 47] := branch (takeCase row_7_1_2_3_1 (capEnd (by decide)))

private lemma row_7_1_2 : certified 7854129591 7079174400 [23, 37, 47] := branch (takeCase row_7_1_2_1 (takeCase row_7_1_2_2 (takeCase row_7_1_2_3 (capEnd (by decide)))))

private lemma row_7_1_3_1_1 : certified 113625692792997 109776549888000 [47] := branch (takeCase (fun _ => quick 1691333796440617 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_7_1_3_1_2 : certified 4204150633340889 4064621202432000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_1_3_1 : certified 3070964670081 2888856576000 [37, 47] := branch (takeCase row_7_1_3_1_1 (takeCase row_7_1_3_1_2 (capEnd (by decide))))

private lemma row_7_1_3_2_1 : certified 2613390934238931 2529434670336000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_1_3_2 : certified 70632187411863 66564070272000 [37, 47] := branch (takeCase row_7_1_3_2_1 (capEnd (by decide)))

private lemma row_7_1_3 : certified 133520203047 120369024000 [23, 37, 47] := branch (takeCase row_7_1_3_1 (takeCase row_7_1_3_2 (capEnd (by decide))))

private lemma row_7_1_4_1_1 : certified 1931636777480949 1866222378086400 [47] := branch (takeCase (fun _ => quick 24542474877083801 (by decide)) (capEnd (by decide)))

private lemma row_7_1_4_1 : certified 52206399391377 49111115212800 [37, 47] := branch (takeCase row_7_1_4_1_1 (capEnd (by decide)))

private lemma row_7_1_4 : certified 2269843451799 2046296467200 [23, 37, 47] := branch (takeCase row_7_1_4_1 (capEnd (by decide)))

private lemma row_7_1 : certified 27176919 23059200 [17, 23, 37, 47] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1_1 : certified 4324853358903 4195483084800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_7_2_1_1_2 : certified 160019574279411 155343281587200 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_7_2_1_1_3 : certified 5920724248338207 5747811826176000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_1 : certified 116887928619 110407449600 [37, 47] := branch (takeCase row_7_2_1_1_1 (takeCase row_7_2_1_1_2 (takeCase row_7_2_1_1_3 (capEnd (by decide)))))

private lemma row_7_2_1_2_1 : certified 99471627254769 96670922745600 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide))))

private lemma row_7_2_1_2_2 : certified 3680450208426453 3579368113238400 [47] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_2 : certified 2688422358237 2543971651200 [37, 47] := branch (takeCase row_7_2_1_2_1 (takeCase row_7_2_1_2_2 (capEnd (by decide))))

private lemma row_7_2_1_3_1 : certified 2287847426859687 2223606034944000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_3 : certified 61833714239451 58515948288000 [37, 47] := branch (takeCase row_7_2_1_3_1 (capEnd (by decide)))

private lemma row_7_2_1 : certified 5082083853 4600310400 [23, 37, 47] := branch (takeCase row_7_2_1_1 (takeCase row_7_2_1_2 (takeCase row_7_2_1_3 (capEnd (by decide)))))

private lemma row_7_2_2_1_1 : certified 73522507101351 71556294835200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_7_2_2_1_2 : certified 2720332762749987 2649465969292800 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2_1 : certified 1987094786523 1883060390400 [37, 47] := branch (takeCase row_7_2_2_1_1 (takeCase row_7_2_2_1_2 (capEnd (by decide))))

private lemma row_7_2_2_2_1 : certified 1691017663331073 1648776293494400 [47] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2_2 : certified 45703180090029 43388849828800 [37, 47] := branch (takeCase row_7_2_2_2_1 (capEnd (by decide)))

private lemma row_7_2_2 : certified 86395425501 78460849600 [23, 37, 47] := branch (takeCase row_7_2_2_1 (takeCase row_7_2_2_2 (capEnd (by decide))))

private lemma row_7_2_3_1_1 : certified 1249882620722967 1216690094592000 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_2_3_1 : certified 33780611370891 32018160384000 [37, 47] := branch (takeCase row_7_2_3_1_1 (capEnd (by decide)))

private lemma row_7_2_3 : certified 1468722233517 1334090016000 [23, 37, 47] := branch (takeCase row_7_2_3_1 (capEnd (by decide)))

private lemma row_7_2 : certified 298946109 255572800 [17, 23, 37, 47] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (capEnd (by decide)))))

private lemma row_7_3_1_1_1 : certified 47573386947933 46181858918400 [47] := branch (takeCase (fun _ => quick 725900569641553 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_7_3_1_1_2 : certified 1760215317073521 1709944092057600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1_1 : certified 1285767214809 1215312076800 [37, 47] := branch (takeCase row_7_3_1_1_1 (takeCase row_7_3_1_1_2 (capEnd (by decide))))

private lemma row_7_3_1_2_1 : certified 1094187899802459 1064106999244800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1_2 : certified 29572645940607 28002815769600 [37, 47] := branch (takeCase row_7_3_1_2_1 (capEnd (by decide)))

private lemma row_7_3_1 : certified 55902922383 50638003200 [23, 37, 47] := branch (takeCase row_7_3_1_1 (takeCase row_7_3_1_2 (capEnd (by decide))))

private lemma row_7_3_2_1_1 : certified 808747578114861 787657260441600 [47] := branch (takeCase (fun _ => quick 10498514366406209 (by decide)) (capEnd (by decide)))

private lemma row_7_3_2_1 : certified 21858042651753 20727822643200 [37, 47] := branch (takeCase row_7_3_2_1_1 (capEnd (by decide)))

private lemma row_7_3_2 : certified 950349680511 863659276800 [23, 37, 47] := branch (takeCase row_7_3_2_1 (capEnd (by decide)))

private lemma row_7_3 : certified 3288407199 2813222400 [17, 23, 37, 47] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (capEnd (by decide))))

private lemma row_7_4_1_1_1 : certified 523307256427263 508031993088000 [47] := branch (takeCase (fun _ => quick 5006233949336723 (by decide)) (capEnd (by decide)))

private lemma row_7_4_1_1 : certified 14143439362899 13369262976000 [37, 47] := branch (takeCase row_7_4_1_1_1 (capEnd (by decide)))

private lemma row_7_4_1 : certified 614932146213 557052624000 [23, 37, 47] := branch (takeCase row_7_4_1_1 (capEnd (by decide)))

private lemma row_7_4 : certified 36172479189 30947368000 [17, 23, 37, 47] := branch (takeCase row_7_4_1 (capEnd (by decide)))

private lemma row_7_5_1_1_1 : certified 5756379820699893 5588383468953600 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_7_5_1_1 : certified 155577832991889 147062722867200 [37, 47] := branch (takeCase row_7_5_1_1_1 (capEnd (by decide)))

private lemma row_7_5_1 : certified 6764253608343 6127613452800 [23, 37, 47] := branch (takeCase row_7_5_1_1 (capEnd (by decide)))

private lemma row_7_5 : certified 397897271079 340422969600 [17, 23, 37, 47] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7 : certified 2470629 1921600 [11, 17, 23, 37, 47] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (capEnd (by decide)))))))

private lemma row_8_1_1_1_1 : certified 2752179410211 2649779184384 [47] := branch (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 1887 (by decide)) (capEnd (by decide)))))

private lemma row_8_1_1_1_2 : certified 101830638177807 98111560853376 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 28749 (by decide)) (capEnd (by decide))))

private lemma row_8_1_1_1_3 : certified 3767733612578859 3630197482606080 [47] := branch (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_1 : certified 74383227303 69731031168 [37, 47] := branch (takeCase row_8_1_1_1_1 (takeCase row_8_1_1_1_2 (takeCase row_8_1_1_1_3 (capEnd (by decide)))))

private lemma row_8_1_1_2_1 : certified 63300126434853 61055328706848 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_8_1_1_2_2 : certified 2342104678089561 2260653881329872 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_2 : certified 1710814227969 1606719176496 [37, 47] := branch (takeCase row_8_1_1_2_1 (takeCase row_8_1_1_2_2 (capEnd (by decide))))

private lemma row_8_1_1_3_1 : certified 1455902908001619 1404382967723520 [47] := branch (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_3 : certified 39348727243287 36957446519040 [37, 47] := branch (takeCase row_8_1_1_3_1 (capEnd (by decide)))

private lemma row_8_1_1 : certified 3234053361 2905459632 [23, 37, 47] := branch (takeCase row_8_1_1_1 (takeCase row_8_1_1_2 (takeCase row_8_1_1_3 (capEnd (by decide)))))

private lemma row_8_1_2_1_1 : certified 46787049973587 45193456089216 [47] := branch (takeCase (fun _ => quick 111 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_8_1_2_1_2 : certified 1731120849022719 1673347176777024 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2_1 : certified 1264514864151 1189301476032 [37, 47] := branch (takeCase row_8_1_2_1_1 (takeCase row_8_1_2_1_2 (capEnd (by decide))))

private lemma row_8_1_2_2_1 : certified 1076102149392501 1041332550722352 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2_2 : certified 29083841875473 27403488176904 [37, 47] := branch (takeCase row_8_1_2_2_1 (capEnd (by decide)))

private lemma row_8_1_2 : certified 54978907137 49554228168 [23, 37, 47] := branch (takeCase row_8_1_2_1 (takeCase row_8_1_2_2 (capEnd (by decide))))

private lemma row_8_1_3_1_1 : certified 795379849550979 768435963471360 [47] := branch (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide)))

private lemma row_8_1_3_1 : certified 21496752690567 20221999038720 [37, 47] := branch (takeCase row_8_1_3_1_1 (capEnd (by decide)))

private lemma row_8_1_3 : certified 934641421329 842583293280 [23, 37, 47] := branch (takeCase row_8_1_3_1 (capEnd (by decide)))

private lemma row_8_1 : certified 190238433 161414424 [17, 23, 37, 47] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (capEnd (by decide)))))

private lemma row_8_2_1_1_1 : certified 30273973512321 29368385960256 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide))))

private lemma row_8_2_1_1_2 : certified 1120137019955877 1087403132791584 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_1 : certified 818215500333 772852262112 [37, 47] := branch (takeCase row_8_2_1_1_1 (takeCase row_8_2_1_1_2 (capEnd (by decide))))

private lemma row_8_2_1_2_1 : certified 696301390783383 676696559834232 [47] := branch (takeCase (fun _ => quick 5439 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_2 : certified 18818956507659 17807804206164 [37, 47] := branch (takeCase row_8_2_1_2_1 (capEnd (by decide)))

private lemma row_8_2_1 : certified 35574586971 32202177588 [23, 37, 47] := branch (takeCase row_8_2_1_1 (takeCase row_8_2_1_2 (capEnd (by decide))))

private lemma row_8_2_2_1_1 : certified 514657549709457 500894138322144 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_8_2_2_1 : certified 13909663505661 13181424692688 [37, 47] := branch (takeCase row_8_2_2_1_1 (capEnd (by decide)))

private lemma row_8_2_2 : certified 604767978507 549226028862 [23, 37, 47] := branch (takeCase row_8_2_2_1 (capEnd (by decide)))

private lemma row_8_2_3_1_1 : certified 8749178345060769 8516831928474240 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_8_2_3_1 : certified 236464279596237 224127156012480 [37, 47] := branch (takeCase row_8_2_3_1_1 (capEnd (by decide)))

private lemma row_8_2_3 : certified 10281055634619 9338631500520 [23, 37, 47] := branch (takeCase row_8_2_3_1 (capEnd (by decide)))

private lemma row_8_2 : certified 2092622763 1789009866 [17, 23, 37, 47] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1_1_1 : certified 333013708635531 323273060494848 [47] := branch (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide)))

private lemma row_8_3_1_1 : certified 9000370503663 8507185802496 [37, 47] := branch (takeCase row_8_3_1_1_1 (capEnd (by decide)))

private lemma row_8_3_1_2_1 : certified 7659315298617213 7448750102235456 [47] := branch (takeCase (fun _ => quick 777 (by decide)) (capEnd (by decide)))

private lemma row_8_3_1_2 : certified 207008521584249 196019739532512 [37, 47] := branch (takeCase row_8_3_1_2_1 (capEnd (by decide)))

private lemma row_8_3_1 : certified 391320456681 354466075104 [23, 37, 47] := branch (takeCase row_8_3_1_1 (takeCase row_8_3_1_2 (capEnd (by decide))))

private lemma row_8_3_2_1_1 : certified 5661233046804027 5513601642884352 [47] := branch (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide)))

private lemma row_8_3_2_1 : certified 153006298562271 145094780075904 [37, 47] := branch (takeCase row_8_3_2_1_1 (capEnd (by decide)))

private lemma row_8_3_2 : certified 6652447763577 6045615836496 [23, 37, 47] := branch (takeCase row_8_3_2_1 (capEnd (by decide)))

private lemma row_8_3 : certified 23018850393 19692559728 [17, 23, 37, 47] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1_1_1 : certified 3663150794990841 3556224480375360 [47] := branch (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide)))

private lemma row_8_4_1_1 : certified 99004075540293 93584854746720 [37, 47] := branch (takeCase row_8_4_1_1_1 (capEnd (by decide)))

private lemma row_8_4_1 : certified 4304525023491 3899368947780 [23, 37, 47] := branch (takeCase row_8_4_1_1 (capEnd (by decide)))

private lemma row_8_4 : certified 253207354323 216631608210 [17, 23, 37, 47] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8 : certified 17294403 13451202 [11, 17, 23, 37, 47] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (capEnd (by decide))))))

private lemma row_9_1_1_1_1 : certified 19265255871477 18548454684672 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 1221 (by decide)) (capEnd (by decide))))

private lemma row_9_1_1_1_2 : certified 712814467244649 686780940561408 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_1 : certified 520682591121 488117228544 [37, 47] := branch (takeCase row_9_1_1_1_1 (takeCase row_9_1_1_1_2 (capEnd (by decide))))

private lemma row_9_1_1_2_1 : certified 443100885043971 427387310025984 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_2 : certified 11975699595783 11247034474368 [37, 47] := branch (takeCase row_9_1_1_2_1 (capEnd (by decide)))

private lemma row_9_1_1 : certified 22638373527 20338217856 [23, 37, 47] := branch (takeCase row_9_1_1_1 (takeCase row_9_1_1_2 (capEnd (by decide))))

private lemma row_9_1_2_1_1 : certified 327509349815109 316354199344128 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_9_1_2_1 : certified 8851604049057 8325110509056 [37, 47] := branch (takeCase row_9_1_2_1_1 (capEnd (by decide)))

private lemma row_9_1_2_2_1 : certified 7532715045747507 7289328009887616 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_1_2_2 : certified 203586893128311 191824421312832 [37, 47] := branch (takeCase row_9_1_2_2_1 (capEnd (by decide)))

private lemma row_9_1_2 : certified 384852349959 346879604544 [23, 37, 47] := branch (takeCase row_9_1_2_1 (takeCase row_9_1_2_2 (capEnd (by decide))))

private lemma row_9_1_3_1_1 : certified 5567658946856853 5379051858554880 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_9_1_3_1 : certified 150477268833969 141553996277760 [37, 47] := branch (takeCase row_9_1_3_1_1 (capEnd (by decide)))

private lemma row_9_1_3 : certified 6542489949303 5898083178240 [23, 37, 47] := branch (takeCase row_9_1_3_1 (capEnd (by decide)))

private lemma row_9_1 : certified 1331669031 1129900992 [17, 23, 37, 47] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1_1_1 : certified 211917814586247 205578706088448 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_2_1_1_2 : certified 7840959139691139 7611822091222272 [47] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_9_2_1_1 : certified 5727508502331 5409965949696 [37, 47] := branch (takeCase row_9_2_1_1_1 (takeCase row_9_2_1_1_2 (capEnd (by decide))))

private lemma row_9_2_1_2_1 : certified 4874109735483681 4736876019454656 [47] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_9_2_1_2 : certified 131732695553613 124654632090912 [37, 47] := branch (takeCase row_9_2_1_2_1 (capEnd (by decide)))

private lemma row_9_2_1 : certified 249022108797 225415247904 [23, 37, 47] := branch (takeCase row_9_2_1_1 (takeCase row_9_2_1_2 (capEnd (by decide))))

private lemma row_9_2_2_1_1 : certified 3602602847966199 3506259042730752 [47] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_2_2_1 : certified 97367644539627 92269974808704 [37, 47] := branch (takeCase row_9_2_2_1_1 (capEnd (by decide)))

private lemma row_9_2_2 : certified 4233375849549 3844582283696 [23, 37, 47] := branch (takeCase row_9_2_2_1 (capEnd (by decide)))

private lemma row_9_2 : certified 14648359341 12523069328 [17, 23, 37, 47] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1_1_1 : certified 2331095960448717 2262911471529984 [47] := branch (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide)))

private lemma row_9_3_1_1 : certified 63002593525641 59550301882368 [37, 47] := branch (takeCase row_9_3_1_1_1 (capEnd (by decide)))

private lemma row_9_3_1 : certified 2739243196767 2481262578432 [23, 37, 47] := branch (takeCase row_9_3_1_1 (capEnd (by decide)))

private lemma row_9_3 : certified 161131952751 137847921024 [17, 23, 37, 47] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9 : certified 121060821 94158416 [11, 17, 23, 37, 47] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (capEnd (by decide)))))

private lemma row_10_1_1_1_1 : certified 134856791100339 129839183186688 [47] := branch (takeCase (fun _ => quick 1802033227050847 (by decide)) (takeCase (fun _ => quick 111 (by decide)) (capEnd (by decide))))

private lemma row_10_1_1_1_2 : certified 4989701270712543 4807466598517632 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_10_1_1_1 : certified 3644778137847 3416820610176 [37, 47] := branch (takeCase row_10_1_1_1_1 (takeCase row_10_1_1_1_2 (capEnd (by decide))))

private lemma row_10_1_1_2_1 : certified 3101706195307797 2991711179259936 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_10_1_1_2 : certified 83829897170481 78729241559472 [37, 47] := branch (takeCase row_10_1_1_2_1 (capEnd (by decide)))

private lemma row_10_1_1 : certified 158468614689 142367525424 [23, 37, 47] := branch (takeCase row_10_1_1_1 (takeCase row_10_1_1_2 (capEnd (by decide))))

private lemma row_10_1_2_1_1 : certified 2292565448705763 2214479402128512 [47] := branch (takeCase (fun _ => quick 28001908031086703 (by decide)) (capEnd (by decide)))

private lemma row_10_1_2_1 : certified 61961228343399 58275773740224 [37, 47] := branch (takeCase row_10_1_2_1_1 (capEnd (by decide)))

private lemma row_10_1_2 : certified 2693966449713 2428157239176 [23, 37, 47] := branch (takeCase row_10_1_2_1 (capEnd (by decide)))

private lemma row_10_1 : certified 9321683217 7909306968 [17, 23, 37, 47] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1_1_1 : certified 1483424702103729 1439050946985792 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_10_2_1_1 : certified 40092559516317 37869761762784 [37, 47] := branch (takeCase row_10_2_1_1_1 (capEnd (by decide)))

private lemma row_10_2_1 : certified 1743154761579 1577906740116 [23, 37, 47] := branch (takeCase row_10_2_1_1 (capEnd (by decide)))

private lemma row_10_2 : certified 102538515387 87661485562 [17, 23, 37, 47] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10 : certified 847425747 659108914 [11, 17, 23, 37, 47] := branch (takeCase row_10_1 (takeCase row_10_2 (capEnd (by decide))))

private lemma row_11_1_1_1_1 : certified 943997537702373 908874282700800 [47] := branch (takeCase (fun _ => quick 3066342044430313 (by decide)) (capEnd (by decide)))

private lemma row_11_1_1_1 : certified 25513446964929 23917744281600 [37, 47] := branch (takeCase row_11_1_1_1_1 (capEnd (by decide)))

private lemma row_11_1_1 : certified 1109280302823 996572678400 [23, 37, 47] := branch (takeCase row_11_1_1_1 (capEnd (by decide)))

private lemma row_11_1 : certified 65251782519 55365148800 [17, 23, 37, 47] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11 : certified 5931980229 4613762400 [11, 17, 23, 37, 47] := branch (takeCase row_11_1 (capEnd (by decide)))

private lemma row_12_1_1_1_1 : certified 6607982763916611 6362119979299584 [47] := branch (takeCase (fun _ => quick 79287172590765199 (by decide)) (capEnd (by decide)))

private lemma row_12_1_1_1 : certified 178594128754503 167424209981568 [37, 47] := branch (takeCase row_12_1_1_1_1 (capEnd (by decide)))

private lemma row_12_1_1 : certified 7764962119761 6976008749232 [23, 37, 47] := branch (takeCase row_12_1_1_1 (capEnd (by decide)))

private lemma row_12_1 : certified 456762477633 387556041624 [17, 23, 37, 47] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12 : certified 41523861603 32296336802 [11, 17, 23, 37, 47] := branch (takeCase row_12_1 (capEnd (by decide)))

private lemma row : certified 3 2 [7, 11, 17, 23, 37, 47] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (capEnd (by decide))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 7, 11, 17, 21, 23, 33, 37, 47, 51, 69, 77, 111, 119, 141, 161, 187, 231, 253, 259, 329, 357, 391, 407, 483, 517, 561, 629, 759, 777, 799, 851, 987, 1081, 1173, 1221, 1309, 1551, 1739, 1771, 1887, 2397, 2553, 2737, 2849, 3243, 3619, 3927, 4301, 4403, 5217, 5313, 5593, 5957, 6919, 7567, 8211, 8547, 8789, 9361, 10857, 11891, 12173, 12903, 13209, 14467, 16779, 17871, 18377, 19129, 20757, 22701, 26367, 28083, 29563, 30107, 35673, 36519, 39997, 43401, 48433, 55131, 57387, 61523, 65527, 83237, 88689, 90321, 101269, 119991, 128639, 133903, 145299, 159137, 184569, 196581, 202147, 206941, 249711, 279979, 303807, 325193, 385917, 401709, 439967, 477411, 606441, 620823, 679949, 839937, 975579, 1113959, 1319901, 1415029, 2039847, 2276351, 3079769, 3341877, 4245087, 4759643, 6829053, 7479439, 9239307, 14278929, 22438317, 52356073]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 157068219 21 17 145511493 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (lo : E < 17)
    (he : 2*A*3+E = sig (A*3)) (ho : Odd A) (mult : 4 ∣ sig (A*3))
    (ne : sig (A*3) ≠ 2*(A*3)+6) (tiny : sig (A*3) ≠ 2*(A*3)+2) : E=10 ∨ E=14 := by
  obtain ⟨v,hv⟩ := ho
  omega

set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q)
    (c d e f g h a b : ℕ) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 3*7^c*11^d*17^e*23^f*37^g*47^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 3*7^c*11^d*17^e*23^f*37^g*47^h
  let D := 2*geomSum 7 c*geomSum 11 d*geomSum 17 e*geomSum 23 f*geomSum 37 g*geomSum 47 h
  let m := p^a*q^b
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 157068219 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow hc.ne' 7)) (Nat.le_self_pow hd.ne' 11))
      (Nat.le_self_pow he.ne' 17)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 37)) (Nat.le_self_pow hh.ne' 47))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 49^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 49^8 ≤ m := by
      rw [show 49^8=49^7*49 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 157068219*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=3) (by decide) (by decide)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=11) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=17) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=37) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sv : sig (1*N) = 2*D := by
    have base : sig 3 = 4 := by decide
    rw [show 1*N = 3*7^c*11^d*17^e*23^f*37^g*47^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*23^f*37^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*23^f) (37^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d) (17^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c) (11^d) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3) (7^c) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 7),
      sigSum (by norm_num : Nat.Prime 11),
      sigSum (by norm_num : Nat.Prime 17),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 37),
      sigSum (by norm_num : Nat.Prime 47)]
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
  have lim : 1*N*49^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,gap,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(1*N*m) < sig (1*N*m) := by
      have up : 1*N*m < wt (1*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 157068219 vl (by decide)
  have ratio : N*48^2 < D*49^2 := by
    have t := Nat.mul_le_mul (geomRate (show 48+1≤p by omega) a) (geomRate (show 48+1≤q by omega) b)
    have r : 48^2*(geomSum p a * geomSum q b) ≤ 49^2*(p^a*q^b) := by convert t using 1 <;> ring
    have act := Nat.mul_lt_mul_of_pos_left ab (by decide : 0<48^2)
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
  let M := 7^(c-1)*11^(d-1)*17^(e-1)*23^(f-1)*37^(g-1)*47^(h-1)*m
  have en : 1*N*m = 157068219*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 37) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 3 < x) : x.Coprime 3 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have co : (52356073*M).Coprime 3 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 157068219*M = 52356073*M*3 := by ring
  rw [rel] at ne mult tiny
  refine concludeBand rel co bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (52356073*M) := (show Odd 52356073 by decide).mul
    (((((((show Odd 7 by decide).pow.mul (show Odd 11 by decide).pow).mul (show Odd 17 by decide).pow).mul (show Odd 23 by decide).pow).mul (show Odd 37 by decide).pow).mul (show Odd 47 by decide).pow).mul ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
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
  closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (37, 1, false), (47, 1, false)] 49 2 (10 ^ 21) := by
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
  have en : n = 3*7^e1*11^e2*17^e3*23^e4*37^e5*47^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e1 e2 e3 e4 e5 e6 a b he1 he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := caseK
