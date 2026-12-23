import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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

private def limit (N D : ℕ) := max 73 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*73*(3000000*73) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*73+1) ≤ N*u*(3000000*73) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*73+1) ≤ N*u^2*(3000000*73))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 73 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*73^3*(3000000*73)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*73 ≤ q := by omega
  have pp : 73 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*73 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 73^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<73) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 73^3 ≤ p^a*q^(b-1) := by
      have l : 73^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 73^3=73*73^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 73 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*73+1) ≤ N*p^a*(3000000*73) := by
    have t : D*(u+1)*(3000000*73+1) ≤ N*u*(3000000*73) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*73+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*73 ≤ q-3000000*73 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    73 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 73 n)
    (cap : 10^21 ≤ 3*(N*(73+2*n)^a)*(73+2*n) ∨
      D*(73+2*n)^2 ≤ N*(72+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 73+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (72+2*n) (by omega)
      rw [show 72+2*n+1 = 73+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (72+2*n)^2*x) eq
      have pos : 0 < (72+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-36) (by omega)
  rw [show 73+2*(k-36)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*73^2≤N*72^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*73^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*73^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*73^2) :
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
private lemma z_1_1_1_1_11_73 : safe 62519405 61931520 1 73 48 :=
  scan_sound 62519405 61931520 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(1328893739,38),(394514749,36),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1019358343,27),(3,0),(1010547155,25),(7,0),(3,0),(115,0),(1316311819,22),(3,0),(11,0),(5,0),(3,0),(892956629,19),(95,0),(3,0),(5,0),(1426692877,18),(3,0),(7,0),(367466419,16),(3,0),(1137147743,15)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_169 : safe 62519405 61931520 1 169 22 :=
  scan_sound 62519405 61931520 1 169 [(13,0),(3,0),(1832295677,15),(5,0),(3,0),(1509312419,14),(65,0),(3,0),(5,0),(11,0),(3,0),(1096982087,12),(1488907321,12),(3,0),(1593227429,11),(1051388479,11),(3,0),(7,0),(5,0),(3,0),(11,0),(1676069251,10)] (by decide)
private lemma b_1_1_1_1_11 : barrier 62519405 61931520 1 := block (n:=70) (join z_1_1_1_1_11_73 z_1_1_1_1_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_73 : safe 62519405 61931520 2 73 48 :=
  scan_sound 62519405 61931520 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(136178872849,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(75669032953,0),(3,0),(104231370865,0),(7,0),(3,0),(140652611881,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(219914018665,0),(3,0),(5,0),(206264164657,0),(3,0),(7,0),(95,0),(3,0),(317239487113,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_169 : safe 62519405 61931520 2 169 22 :=
  scan_sound 62519405 61931520 2 169 [(13,0),(3,0),(349098379153,0),(5,0),(3,0),(254966314321,0),(71674433281,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(410501894521,0),(3,0),(95,0),(188885713609,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 62519405 61931520 2 := block (n:=70) (join z_1_1_1_1_12_73 z_1_1_1_1_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_73 : safe 62519405 61931520 3 73 48 :=
  scan_sound 62519405 61931520 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(5135196786947,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11823219995527,0),(3,0),(1848158060795,0),(7,0),(3,0),(115,0),(29593952660899,0),(3,0),(11,0),(5,0),(3,0),(25715247813629,0),(1235,0),(3,0),(5,0),(9825403743397,0),(3,0),(7,0),(39627336497563,0),(3,0),(48096126431567,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_169 : safe 62519405 61931520 3 169 22 :=
  scan_sound 62519405 61931520 3 169 [(13,0),(3,0),(46142849592053,0),(5,0),(3,0),(55684981959659,0),(65,0),(3,0),(5,0),(11,0),(3,0),(72505850583239,0),(19130376570553,0),(3,0),(68639598141677,0),(36350828752879,0),(3,0),(7,0),(5,0),(3,0),(11,0),(84070373784715,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 62519405 61931520 3 := block (n:=70) (join z_1_1_1_1_13_73 z_1_1_1_1_13_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_73 : safe 62519405 61931520 4 73 48 :=
  scan_sound 62519405 61931520 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(1212954775648201,0),(155,0),(3,0),(786369635859769,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3116375735240953,0),(3,0),(347752357667881,0),(7,0),(3,0),(854266792856665,0),(3498294310457929,0),(3,0),(11,0),(5,0),(3,0),(3012395350123465,0),(145504220750041,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(355,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_169 : safe 62519405 61931520 4 169 22 :=
  scan_sound 62519405 61931520 4 169 [(13,0),(3,0),(10331024339793001,0),(5,0),(3,0),(4865219302806505,0),(13244042704935241,0),(3,0),(5,0),(11,0),(3,0),(16058862197907961,0),(11339428543646713,0),(3,0),(6859968048239113,0),(355,0),(3,0),(7,0),(5,0),(3,0),(11,0),(21580776995816041,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 62519405 61931520 4 := block (n:=70) (join z_1_1_1_1_14_73 z_1_1_1_1_14_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_73 : safe 62519405 61931520 5 73 30 :=
  scan_sound 62519405 61931520 5 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(1235,0),(54108170928357229,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0),(345806630139334883,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 62519405 61931520 5 := block (n:=30) z_1_1_1_1_15_73 (by decide)
private lemma b_1_1_1_1_16 : barrier 62519405 61931520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 62519405 61931520 [] := by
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
private lemma z_1_1_1_1_21_73 : safe 4438877755 4397998080 1 73 48 :=
  scan_sound 4438877755 4397998080 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(68693936219,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(19299619265,0),(3,0),(20375514133,0),(7,0),(3,0),(115,0),(14444125469,0),(3,0),(11,0),(5,0),(3,0),(54857226499,0),(95,0),(3,0),(5,0),(124289968139,0),(3,0),(7,0),(131489640245,0),(3,0),(61869845545,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_169 : safe 4438877755 4397998080 1 169 24 :=
  scan_sound 4438877755 4397998080 1 169 [(13,0),(3,0),(144165633691,0),(5,0),(3,0),(138684622789,0),(65,0),(3,0),(5,0),(11,0),(3,0),(123947807233,0),(38777827199,0),(3,0),(137023553971,0),(5492210249,0),(3,0),(7,0),(5,0),(3,0),(11,0),(176280741605,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 4438877755 4397998080 1 := block (n:=72) (join z_1_1_1_1_21_73 z_1_1_1_1_21_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_73 : safe 4438877755 4397998080 2 73 48 :=
  scan_sound 4438877755 4397998080 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(2001154465511,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5414814830015,0),(3,0),(5456184380807,0),(7,0),(3,0),(8085264184079,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(17098696280783,0),(3,0),(5,0),(4412656035527,0),(3,0),(7,0),(95,0),(3,0),(14836650940079,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_169 : safe 4438877755 4397998080 2 169 24 :=
  scan_sound 4438877755 4397998080 2 169 [(13,0),(3,0),(15014698835303,0),(5,0),(3,0),(18148703535527,0),(7151402992247,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(5750325911615,0),(3,0),(95,0),(31698888277103,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 4438877755 4397998080 2 := block (n:=72) (join z_1_1_1_1_22_73 z_1_1_1_1_22_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_73 : safe 4438877755 4397998080 3 73 48 :=
  scan_sound 4438877755 4397998080 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1331821933187777,0),(3,0),(1983259769972653,0),(7,0),(3,0),(115,0),(2016089004364229,0),(3,0),(11,0),(5,0),(3,0),(2589129247641499,0),(1235,0),(3,0),(5,0),(627289456029107,0),(3,0),(7,0),(288245585451533,0),(3,0),(3303079970427577,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_169 : safe 4438877755 4397998080 3 169 24 :=
  scan_sound 4438877755 4397998080 3 169 [(13,0),(3,0),(3742696370779363,0),(5,0),(3,0),(1792273096052029,0),(65,0),(3,0),(5,0),(11,0),(3,0),(2278210456920961,0),(4992357151244543,0),(3,0),(2851557779276587,0),(127863576596249,0),(3,0),(7,0),(5,0),(3,0),(11,0),(682931335276445,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 4438877755 4397998080 3 := block (n:=72) (join z_1_1_1_1_23_73 z_1_1_1_1_23_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_73 : safe 4438877755 4397998080 4 73 39 :=
  scan_sound 4438877755 4397998080 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(155,0),(3,0),(14311245780153983,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(76255465495563455,0),(3,0),(184473514920943631,0),(7,0),(3,0),(310752745318497887,0),(232196753383821551,0),(3,0),(11,0),(5,0),(3,0),(84475436591477615,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 4438877755 4397998080 4 := block (n:=39) z_1_1_1_1_24_73 (by decide)
private lemma b_1_1_1_1_25 : barrier 4438877755 4397998080 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 4438877755 4397998080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 4438877755 4397998080 [] := by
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

private lemma row_1_1_1_1 : certified 880555 860160 [71] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 10981208521 (by decide)) (takeCase (fun _ => quick 3486064498031 (by decide)) (takeCase (fun _ => quick 274502050594201 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_73 : safe 1938101555 1921812480 1 73 48 :=
  scan_sound 1938101555 1921812480 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(25783608985,0),(3,0),(14668414925,0),(7,0),(3,0),(115,0),(42571186069,0),(3,0),(11,0),(5,0),(3,0),(30943371659,0),(95,0),(3,0),(5,0),(11999330131,0),(3,0),(7,0),(7553664493,0),(3,0),(55862253761,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_169 : safe 1938101555 1921812480 1 169 35 :=
  scan_sound 1938101555 1921812480 1 169 [(13,0),(3,0),(33769131875,0),(5,0),(3,0),(12358326269,0),(65,0),(3,0),(5,0),(11,0),(3,0),(40584150233,0),(61201959079,0),(3,0),(47612853947,0),(9068925409,0),(3,0),(7,0),(5,0),(3,0),(11,0),(33203362333,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21081936889,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 1938101555 1921812480 1 := block (n:=83) (join z_1_1_1_2_11_73 z_1_1_1_2_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_73 : safe 1938101555 1921812480 2 73 48 :=
  scan_sound 1938101555 1921812480 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2477068236007,0),(3,0),(2085299051887,0),(7,0),(3,0),(6283462825399,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(8001391681399,0),(3,0),(5,0),(1708082986159,0),(3,0),(7,0),(95,0),(3,0),(676902258775,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_169 : safe 1938101555 1921812480 2 169 35 :=
  scan_sound 1938101555 1921812480 2 169 [(13,0),(3,0),(3827112608335,0),(5,0),(3,0),(7222182364303,0),(1609388836063,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(6006855383911,0),(3,0),(95,0),(7196153618455,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(16870759003687,0),(3,0),(460683281839,0),(12280387825855,0),(3,0),(17930606494327,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 1938101555 1921812480 2 := block (n:=83) (join z_1_1_1_2_12_73 z_1_1_1_2_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_73 : safe 1938101555 1921812480 3 73 48 :=
  scan_sound 1938101555 1921812480 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(616047285370777,0),(3,0),(406444911670181,0),(7,0),(3,0),(115,0),(430654855025149,0),(3,0),(11,0),(5,0),(3,0),(20747671132259,0),(1235,0),(3,0),(5,0),(1282981248576187,0),(3,0),(7,0),(546613079598853,0),(3,0),(356438629951697,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_169 : safe 1938101555 1921812480 3 169 35 :=
  scan_sound 1938101555 1921812480 3 169 [(13,0),(3,0),(954767417811563,0),(5,0),(3,0),(1838175486519989,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1701426107675225,0),(1771500089818663,0),(3,0),(2662582564924787,0),(737549597775409,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1289077284734485,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2437047854674873,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 1938101555 1921812480 3 := block (n:=83) (join z_1_1_1_2_13_73 z_1_1_1_2_13_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_73 : safe 1938101555 1921812480 4 73 48 :=
  scan_sound 1938101555 1921812480 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(84288057092842471,0),(3,0),(110645406846028471,0),(7,0),(3,0),(31376321847700615,0),(140560339026905239,0),(3,0),(11,0),(5,0),(3,0),(187973411984615191,0),(114923368390692871,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(355,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_169 : safe 1938101555 1921812480 4 169 4 :=
  scan_sound 1938101555 1921812480 4 169 [(13,0),(3,0),(240498232316818039,0),(5,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 1938101555 1921812480 4 := block (n:=52) (join z_1_1_1_2_14_73 z_1_1_1_2_14_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_73 : safe 1938101555 1921812480 5 73 1 :=
  scan_sound 1938101555 1921812480 5 73 [(0,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 1938101555 1921812480 5 := block (n:=1) z_1_1_1_2_15_73 (by decide)
private lemma b_1_1_1_2_16 : barrier 1938101555 1921812480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 1938101555 1921812480 [] := by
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

private lemma row_1_1_1_2 : certified 27297205 26691840 [71] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 20984233313 (by decide)) (takeCase (fun _ => quick 1273752862999 (by decide)) (takeCase (fun _ => quick 15287535751601 (by decide)) (takeCase (fun _ => quick 4719401520743239 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [71] := branch (takeCase (fun _ => quick 246176086951 (by decide)) (takeCase (fun _ => quick 12816103188641 (by decide)) (takeCase (fun _ => quick 1741484836338391 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [71] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [71] := branch (takeCase (fun _ => quick 154322691547495 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_7 : certified 781495803822955 764190369546240 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 71] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase row_1_1_1_7 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_73 : safe 1437946315 1427005440 1 73 48 :=
  scan_sound 1437946315 1427005440 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(24616209829,0),(7,0),(3,0),(115,0),(8859584813,0),(3,0),(11,0),(5,0),(3,0),(19355399923,0),(95,0),(3,0),(5,0),(7425732731,0),(3,0),(7,0),(26051898053,0),(3,0),(37520703481,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_169 : safe 1437946315 1427005440 1 169 47 :=
  scan_sound 1437946315 1427005440 1 169 [(13,0),(3,0),(35457238027,0),(5,0),(3,0),(45815513173,0),(65,0),(3,0),(5,0),(11,0),(3,0),(8276509009,0),(50465593391,0),(3,0),(51460449955,0),(21447989273,0),(3,0),(7,0),(5,0),(3,0),(11,0),(60449462645,1),(3,0),(5,0),(7,0),(3,0),(13,0),(35552167793,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(66340728193,0),(62855643743,0),(3,0),(5,0),(13,0),(3,0),(36521012509,0),(11,0),(3,0),(61167914095,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1437946315 1427005440 1 := block (n:=95) (join z_1_1_2_1_11_73 z_1_1_2_1_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_73 : safe 1437946315 1427005440 2 73 48 :=
  scan_sound 1437946315 1427005440 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(985292064959,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(2753186851967,0),(3,0),(5,0),(1186825006583,0),(3,0),(7,0),(95,0),(3,0),(642103684703,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_169 : safe 1437946315 1427005440 2 169 47 :=
  scan_sound 1437946315 1427005440 2 169 [(13,0),(3,0),(2582677321367,0),(5,0),(3,0),(7660484931287,0),(2361185157287,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(8763300775151,0),(3,0),(95,0),(7081508257823,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(8729645715887,0),(3,0),(8219784959735,0),(9175699766663,0),(3,0),(1312882718591,0),(5,0),(3,0),(95,0),(4220071032911,0),(3,0),(5,0),(13,0),(3,0),(17164569452231,0),(11,0),(3,0),(10672227564911,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1437946315 1427005440 2 := block (n:=95) (join z_1_1_2_1_12_73 z_1_1_2_1_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_73 : safe 1437946315 1427005440 3 73 48 :=
  scan_sound 1437946315 1427005440 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(675290305120853,0),(3,0),(11,0),(5,0),(3,0),(528028403885323,0),(1235,0),(3,0),(5,0),(514909805810339,0),(3,0),(7,0),(1073851068932381,0),(3,0),(60232549229449,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_169 : safe 1437946315 1427005440 3 169 47 :=
  scan_sound 1437946315 1427005440 3 169 [(13,0),(3,0),(1215810740398291,0),(5,0),(3,0),(641875562898253,0),(65,0),(3,0),(5,0),(11,0),(3,0),(75767120407249,0),(1550223920456111,0),(3,0),(1835564723873179,0),(2130909820919273,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2001082289068973,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2625699229833521,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(1882955729112383,0),(3,0),(5,0),(13,0),(3,0),(3323126244681637,0),(11,0),(3,0),(1933040162057839,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1437946315 1427005440 3 := block (n:=95) (join z_1_1_2_1_13_73 z_1_1_2_1_13_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_73 : safe 1437946315 1427005440 4 73 48 :=
  scan_sound 1437946315 1427005440 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(8079584417557775,0),(26644860655852703,0),(3,0),(11,0),(5,0),(3,0),(119125803772258079,0),(119754404881542287,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(355,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_169 : safe 1437946315 1427005440 4 169 10 :=
  scan_sound 1437946315 1427005440 4 169 [(13,0),(3,0),(47290671261654911,0),(5,0),(3,0),(99152778596625407,0),(264203719519808927,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1437946315 1427005440 4 := block (n:=58) (join z_1_1_2_1_14_73 z_1_1_2_1_14_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_73 : safe 1437946315 1427005440 5 73 3 :=
  scan_sound 1437946315 1427005440 5 73 [(0,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1437946315 1427005440 5 := block (n:=3) z_1_1_2_1_15_73 (by decide)
private lemma b_1_1_2_1_16 : barrier 1437946315 1427005440 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1437946315 1427005440 [] := by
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_73 : safe 102094188365 101337205760 1 73 48 :=
  scan_sound 102094188365 101337205760 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(2440975157483,0),(3,0),(11,0),(5,0),(3,0),(570061479413,0),(95,0),(3,0),(5,0),(2847629292589,0),(3,0),(7,0),(1395210256019,0),(3,0),(560317906367,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_169 : safe 102094188365 101337205760 1 169 48 :=
  scan_sound 102094188365 101337205760 1 169 [(13,0),(3,0),(777065038877,0),(5,0),(3,0),(2835281052803,0),(65,0),(3,0),(5,0),(11,0),(3,0),(130827589031,0),(326895641817,0),(3,0),(2298442727621,0),(3181776098463,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3967895929443,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2389278363271,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(108623040503,0),(940789123369,0),(3,0),(5,0),(13,0),(3,0),(2271965363579,0),(11,0),(3,0),(2133279631001,0),(7,0),(3,0),(226326194783,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_265 : safe 102094188365 101337205760 1 265 3 :=
  scan_sound 102094188365 101337205760 1 265 [(5,0),(3,0),(3981980843453,0)] (by decide)
private lemma b_1_1_2_1_21 : barrier 102094188365 101337205760 1 := block (n:=99) (join z_1_1_2_1_21_73 (join z_1_1_2_1_21_169 z_1_1_2_1_21_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_73 : safe 102094188365 101337205760 2 73 48 :=
  scan_sound 102094188365 101337205760 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(206275595250633,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(150957318484489,0),(3,0),(5,0),(340302794661073,0),(3,0),(7,0),(95,0),(3,0),(415716001019177,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_169 : safe 102094188365 101337205760 2 169 48 :=
  scan_sound 102094188365 101337205760 2 169 [(13,0),(3,0),(464076058155825,0),(5,0),(3,0),(441675198746865,0),(443779663293601,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(177931134822937,0),(3,0),(95,0),(362820193800553,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(687690718319449,0),(3,0),(922505470754769,0),(210147075901633,0),(3,0),(52944504071945,0),(5,0),(3,0),(95,0),(417804167961529,0),(3,0),(5,0),(13,0),(3,0),(558173412019585,0),(11,0),(3,0),(1230127313802649,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_265 : safe 102094188365 101337205760 2 265 3 :=
  scan_sound 102094188365 101337205760 2 265 [(5,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_2_1_22 : barrier 102094188365 101337205760 2 := block (n:=99) (join z_1_1_2_1_22_73 (join z_1_1_2_1_22_169 z_1_1_2_1_22_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_73 : safe 102094188365 101337205760 3 73 48 :=
  scan_sound 102094188365 101337205760 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(33515461729045123,0),(3,0),(11,0),(5,0),(3,0),(51550979382307613,0),(1235,0),(3,0),(5,0),(51550457396749509,0),(3,0),(7,0),(61435145825094011,0),(3,0),(17965601052915119,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_169 : safe 102094188365 101337205760 3 169 36 :=
  scan_sound 102094188365 101337205760 3 169 [(13,0),(3,0),(78052863045182741,0),(5,0),(3,0),(37262596744838603,0),(65,0),(3,0),(5,0),(11,0),(3,0),(17310214722609191,0),(141751188803985241,0),(3,0),(111846330970902029,0),(9610124843382863,0),(3,0),(7,0),(5,0),(3,0),(11,0),(27433118045327979,0),(3,0),(5,0),(7,0),(3,0),(13,0),(104847749037788871,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_2_1_23 : barrier 102094188365 101337205760 3 := block (n:=84) (join z_1_1_2_1_23_73 z_1_1_2_1_23_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_24_73 : safe 102094188365 101337205760 4 73 4 :=
  scan_sound 102094188365 101337205760 4 73 [(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_1_2_1_24 : barrier 102094188365 101337205760 4 := block (n:=4) z_1_1_2_1_24_73 (by decide)
private lemma b_1_1_2_1_25 : barrier 102094188365 101337205760 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_26 : barrier 102094188365 101337205760 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_2 : certified 102094188365 101337205760 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_2_1_21
  · exact b_1_1_2_1_22
  · exact b_1_1_2_1_23
  · exact b_1_1_2_1_24
  · exact b_1_1_2_1_25
  · exact b_1_1_2_1_26

private lemma row_1_1_2_1 : certified 20252765 19819520 [71] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase (fun _ => quick 1357105834271 (by decide)) (takeCase (fun _ => quick 18385894280297 (by decide)) (takeCase (fun _ => quick 2830479748320719 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_73 : safe 44576335765 44281762560 1 73 48 :=
  scan_sound 44576335765 44281762560 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(95,0),(3,0),(5,0),(1044251104805,0),(3,0),(7,0),(736427163803,0),(3,0),(953826239719,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_169 : safe 44576335765 44281762560 1 169 48 :=
  scan_sound 44576335765 44281762560 1 169 [(13,0),(3,0),(1113332833429,0),(5,0),(3,0),(234413541643,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1133327716495,0),(1238138493425,0),(3,0),(106988551933,0),(1508599312583,0),(3,0),(7,0),(5,0),(3,0),(11,0),(375653937131,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1703987832431,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(535747993183,0),(224894203841,0),(3,0),(5,0),(13,0),(3,0),(856908377923,0),(11,0),(3,0),(409109894065,0),(7,0),(3,0),(762449275015,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_265 : safe 44576335765 44281762560 1 265 19 :=
  scan_sound 44576335765 44281762560 1 265 [(5,0),(3,0),(449331319093,0),(1466489255999,0),(3,0),(5,0),(427529861165,0),(3,0),(2155145944921,0),(355,0),(3,0),(7,0),(17,0),(3,0),(904189606813,0),(5,0),(3,0),(13,0),(7,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 44576335765 44281762560 1 := block (n:=115) (join z_1_1_2_2_11_73 (join z_1_1_2_2_11_169 z_1_1_2_2_11_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_73 : safe 44576335765 44281762560 2 73 48 :=
  scan_sound 44576335765 44281762560 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(209496167437097,0),(3,0),(7,0),(95,0),(3,0),(218895024624833,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_169 : safe 44576335765 44281762560 2 169 48 :=
  scan_sound 44576335765 44281762560 2 169 [(13,0),(3,0),(11359562671241,0),(5,0),(3,0),(272796411336521,0),(43882514329721,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(188865241610033,0),(3,0),(95,0),(267113526004481,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(93812061849713,0),(3,0),(340262889616169,0),(238116422694809,0),(3,0),(199259819520161,0),(5,0),(3,0),(95,0),(258358705889489,0),(3,0),(5,0),(13,0),(3,0),(237037478929241,0),(11,0),(3,0),(62744162784689,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_265 : safe 44576335765 44281762560 2 265 19 :=
  scan_sound 44576335765 44281762560 2 265 [(5,0),(3,0),(65,0),(273769287380177,0),(3,0),(5,0),(95,0),(3,0),(80645547112001,0),(413381916277913,0),(3,0),(7,0),(17,0),(3,0),(382707931744793,0),(5,0),(3,0),(13,0),(7,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 44576335765 44281762560 2 := block (n:=115) (join z_1_1_2_2_12_73 (join z_1_1_2_2_12_169 z_1_1_2_2_12_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_73 : safe 44576335765 44281762560 3 73 48 :=
  scan_sound 44576335765 44281762560 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(1669370715222269,0),(3,0),(7,0),(36497306652938051,0),(3,0),(12452410872547159,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_169 : safe 44576335765 44281762560 3 169 48 :=
  scan_sound 44576335765 44281762560 3 169 [(13,0),(3,0),(45710519958767821,0),(5,0),(3,0),(22645842562815763,0),(65,0),(3,0),(5,0),(11,0),(3,0),(17837196757022479,0),(23102886529133681,0),(3,0),(31214044199193349,0),(48183923265089783,0),(3,0),(7,0),(5,0),(3,0),(11,0),(76221567694938803,0),(3,0),(5,0),(7,0),(3,0),(13,0),(55208465497455791,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(97255982896061153,0),(3,0),(5,0),(13,0),(3,0),(78566807617988539,0),(11,0),(3,0),(81623891354728369,0),(7,0),(3,0),(73603393150227511,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_265 : safe 44576335765 44281762560 3 265 15 :=
  scan_sound 44576335765 44281762560 3 265 [(5,0),(3,0),(156674184145806253,0),(148309081502305055,0),(3,0),(5,0),(144038141023904789,0),(3,0),(65,0),(355,0),(3,0),(7,0),(17,0),(3,0),(35532590285521381,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 44576335765 44281762560 3 := block (n:=111) (join z_1_1_2_2_13_73 (join z_1_1_2_2_13_169 z_1_1_2_2_13_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_73 : safe 44576335765 44281762560 4 73 11 :=
  scan_sound 44576335765 44281762560 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 44576335765 44281762560 4 := block (n:=11) z_1_1_2_2_14_73 (by decide)
private lemma b_1_1_2_2_15 : barrier 44576335765 44281762560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 44576335765 44281762560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 44576335765 44281762560 [] := by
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

private lemma row_1_1_2_2 : certified 627835715 615024480 [71] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 559670245831 (by decide)) (takeCase (fun _ => quick 25210186039553 (by decide)) (takeCase (fun _ => quick 824738241447607 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [71] := branch (takeCase (fun _ => quick 6035957372657 (by decide)) (takeCase (fun _ => quick 3836152782247 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [71] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_6 : certified 579819467352515 568007089172320 [71] := branch (takeCase (fun _ => quick 6429124173452849 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 71] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_73 : safe 33072765245 32823705600 1 73 48 :=
  scan_sound 33072765245 32823705600 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(384654124891,0),(3,0),(11,0),(5,0),(3,0),(628918029701,0),(95,0),(3,0),(5,0),(350338043197,0),(3,0),(7,0),(380535863683,0),(3,0),(1074123700847,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_169 : safe 33072765245 32823705600 1 169 48 :=
  scan_sound 33072765245 32823705600 1 169 [(13,0),(3,0),(456062025773,0),(5,0),(3,0),(190141282931,0),(65,0),(3,0),(5,0),(11,0),(3,0),(4556112599,0),(908878520233,0),(3,0),(554256070997,0),(756250236751,0),(3,0),(7,0),(5,0),(3,0),(11,0),(660225015379,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1040130515383,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(153943434791,0),(1216535311609,0),(3,0),(5,0),(13,0),(3,0),(1630790478059,0),(11,0),(3,0),(1386273043817,0),(7,0),(3,0),(1578247616783,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_265 : safe 33072765245 32823705600 1 265 1 :=
  scan_sound 33072765245 32823705600 1 265 [(5,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 33072765245 32823705600 1 := block (n:=97) (join z_1_1_3_1_11_73 (join z_1_1_3_1_11_169 z_1_1_3_1_11_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_73 : safe 33072765245 32823705600 2 73 48 :=
  scan_sound 33072765245 32823705600 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(42625996127641,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(79031767134169,0),(3,0),(5,0),(39584400756001,0),(3,0),(7,0),(95,0),(3,0),(51394517788921,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_169 : safe 33072765245 32823705600 2 169 48 :=
  scan_sound 33072765245 32823705600 2 169 [(13,0),(3,0),(193554199981441,0),(5,0),(3,0),(23772906700609,0),(204441525374449,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(19309469954281,0),(3,0),(95,0),(200846545714489,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(60119794434601,0),(3,0),(132816626388001,0),(318247272277009,0),(3,0),(51880744049881,0),(5,0),(3,0),(95,0),(114383894377609,0),(3,0),(5,0),(13,0),(3,0),(257364226381009,0),(11,0),(3,0),(209286633327721,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_265 : safe 33072765245 32823705600 2 265 1 :=
  scan_sound 33072765245 32823705600 2 265 [(5,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 33072765245 32823705600 2 := block (n:=97) (join z_1_1_3_1_12_73 (join z_1_1_3_1_12_169 z_1_1_3_1_12_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_73 : safe 33072765245 32823705600 3 73 48 :=
  scan_sound 33072765245 32823705600 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(16171455588089971,0),(3,0),(11,0),(5,0),(3,0),(5449663568627501,0),(1235,0),(3,0),(5,0),(46070886935893,0),(3,0),(7,0),(11627139762066667,0),(3,0),(2417537652841823,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_169 : safe 33072765245 32823705600 3 169 48 :=
  scan_sound 33072765245 32823705600 3 169 [(13,0),(3,0),(4057236017772197,0),(5,0),(3,0),(13858682875679291,0),(65,0),(3,0),(5,0),(11,0),(3,0),(34629185788958039,0),(25589806042927657,0),(3,0),(39401312925898013,0),(45016858904433151,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4041405078354139,0),(3,0),(5,0),(7,0),(3,0),(13,0),(8736003692525047,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(70289882993405209,0),(3,0),(5,0),(13,0),(3,0),(10963862546665379,0),(11,0),(3,0),(27299560354489193,0),(7,0),(3,0),(4196772908559167,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_265 : safe 33072765245 32823705600 3 265 1 :=
  scan_sound 33072765245 32823705600 3 265 [(5,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 33072765245 32823705600 3 := block (n:=97) (join z_1_1_3_1_13_73 (join z_1_1_3_1_13_169 z_1_1_3_1_13_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_73 : safe 33072765245 32823705600 4 73 14 :=
  scan_sound 33072765245 32823705600 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 33072765245 32823705600 4 := block (n:=14) z_1_1_3_1_14_73 (by decide)
private lemma b_1_1_3_1_15 : barrier 33072765245 32823705600 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 33072765245 32823705600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 33072765245 32823705600 [] := by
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

private lemma row_1_1_3_1 : certified 465813595 455884800 [71] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 299616826319 (by decide)) (takeCase (fun _ => quick 23227583675449 (by decide)) (takeCase (fun _ => quick 1895996537151359 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [71] := branch (takeCase (fun _ => quick 186379735159 (by decide)) (takeCase (fun _ => quick 8182989813329 (by decide)) (takeCase (fun _ => quick 155335602256039 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [71] := branch (takeCase (fun _ => quick 14687174890039 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 430188637067995 421457747558400 [71] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 71] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [71] := branch (takeCase (fun _ => quick 145461126527 (by decide)) (takeCase (fun _ => quick 7714773967113 (by decide)) (takeCase (fun _ => quick 467614372448303 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [71] := branch (takeCase (fun _ => quick 4148686055585 (by decide)) (takeCase (fun _ => quick 266816144833687 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 319172214598835 312695516117600 [71] := branch (takeCase (fun _ => quick 2997576791053793 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 71] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 71] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [71] := branch (takeCase (fun _ => quick 12235575713423 (by decide)) (takeCase (fun _ => quick 1415317464655737 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [71] := branch (takeCase (fun _ => quick 1470646650128273 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 71] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [71] := branch (takeCase (fun _ => quick 1553152470460489 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 71] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 71] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [31, 71] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 71] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_73 : safe 1187868695 1179795456 1 73 48 :=
  scan_sound 1187868695 1179795456 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17824603511,0),(19,0),(3,0),(5,0),(178706127967,0),(3,0),(7,0),(78627388897,0),(3,0),(21498586373,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_169 : safe 1187868695 1179795456 1 169 48 :=
  scan_sound 1187868695 1179795456 1 169 [(13,0),(3,0),(49354485935,0),(5,0),(3,0),(24170146865,0),(13,0),(3,0),(5,0),(11,0),(3,0),(187057026941,0),(8393810947,0),(3,0),(211255995239,0),(31131921061,0),(3,0),(7,0),(5,0),(3,0),(11,0),(164137639633,0),(3,0),(5,0),(7,0),(3,0),(13,0),(146163028765,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(21064157165,0),(20615207539,0),(3,0),(5,0),(13,0),(3,0),(76292455769,0),(11,0),(3,0),(230850274115,0),(7,0),(3,0),(155872620005,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_265 : safe 1187868695 1179795456 1 265 15 :=
  scan_sound 1187868695 1179795456 1 265 [(5,0),(3,0),(40240779407,0),(233883017101,0),(3,0),(5,0),(285242699767,0),(3,0),(203349393851,0),(71,0),(3,0),(7,0),(17,0),(3,0),(140613595463,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1187868695 1179795456 1 := block (n:=111) (join z_1_2_1_1_11_73 (join z_1_2_1_1_11_169 z_1_2_1_1_11_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_73 : safe 1187868695 1179795456 2 73 48 :=
  scan_sound 1187868695 1179795456 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(31,0),(19628470086163,0),(3,0),(5,0),(11472725322283,0),(3,0),(7,0),(19,0),(3,0),(11754727577203,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_169 : safe 1187868695 1179795456 2 169 48 :=
  scan_sound 1187868695 1179795456 2 169 [(13,0),(3,0),(34503471593035,0),(5,0),(3,0),(21974372452747,0),(20277017599771,0),(3,0),(5,0),(11,0),(3,0),(403,0),(15009034506691,0),(3,0),(19,0),(15740127765811,0),(3,0),(7,0),(5,0),(3,0),(11,0),(403,0),(3,0),(5,0),(7,0),(3,0),(13,0),(17619122945923,0),(3,0),(1422242406187,0),(1610442082939,0),(3,0),(57812686297363,0),(5,0),(3,0),(19,0),(45775551992227,0),(3,0),(5,0),(13,0),(3,0),(47656712483515,0),(11,0),(3,0),(6091066662979,0),(7,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_265 : safe 1187868695 1179795456 2 265 15 :=
  scan_sound 1187868695 1179795456 2 265 [(5,0),(3,0),(13,0),(19788026731939,0),(3,0),(5,0),(19,0),(3,0),(74277790552051,0),(78997987165819,0),(3,0),(7,0),(17,0),(3,0),(83371849231099,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1187868695 1179795456 2 := block (n:=111) (join z_1_2_1_1_12_73 (join z_1_2_1_1_12_169 z_1_2_1_1_12_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_73 : safe 1187868695 1179795456 3 73 48 :=
  scan_sound 1187868695 1179795456 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(437301946138031,0),(247,0),(3,0),(5,0),(852858334406503,0),(3,0),(7,0),(292688031441241,0),(3,0),(354872655858005,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_169 : safe 1187868695 1179795456 3 169 48 :=
  scan_sound 1187868695 1179795456 3 169 [(13,0),(3,0),(377579803007447,0),(5,0),(3,0),(1143882848636873,0),(13,0),(3,0),(5,0),(11,0),(3,0),(5737994338034429,0),(197456935513987,0),(3,0),(128600379636479,0),(1350333492405301,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4797741384487081,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1455877576253917,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(14305627413314515,0),(3,0),(5,0),(13,0),(3,0),(18474870326896961,0),(11,0),(3,0),(2438497077304643,0),(7,0),(3,0),(50513700399605,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_265 : safe 1187868695 1179795456 3 265 15 :=
  scan_sound 1187868695 1179795456 3 265 [(5,0),(3,0),(2654732997381239,0),(17652769895051821,0),(3,0),(5,0),(4936125061525807,0),(3,0),(13,0),(355,0),(3,0),(7,0),(17,0),(3,0),(2791609814782367,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1187868695 1179795456 3 := block (n:=111) (join z_1_2_1_1_13_73 (join z_1_2_1_1_13_169 z_1_2_1_1_13_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_73 : safe 1187868695 1179795456 4 73 48 :=
  scan_sound 1187868695 1179795456 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(138045175566229555,0),(69505711488708835,0),(3,0),(5,0),(31,0),(3,0),(7,0),(31,0),(3,0),(71,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_169 : safe 1187868695 1179795456 4 169 13 :=
  scan_sound 1187868695 1179795456 4 169 [(13,0),(3,0),(61186680211890451,0),(5,0),(3,0),(356961030552925075,0),(36825473380533427,0),(3,0),(5,0),(11,0),(3,0),(74892474626805571,0),(209946871715315011,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1187868695 1179795456 4 := block (n:=61) (join z_1_2_1_1_14_73 z_1_2_1_1_14_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_73 : safe 1187868695 1179795456 5 73 4 :=
  scan_sound 1187868695 1179795456 5 73 [(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1187868695 1179795456 5 := block (n:=4) z_1_2_1_1_15_73 (by decide)
private lemma b_1_2_1_1_16 : barrier 1187868695 1179795456 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1187868695 1179795456 [] := by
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

private lemma row_1_2_1_1 : certified 16730545 16386048 [71] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 21251765285 (by decide)) (takeCase (fun _ => quick 17012628019 (by decide)) (takeCase (fun _ => quick 11828755769525 (by decide)) (takeCase (fun _ => quick 602662405323043 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [71] := branch (takeCase (fun _ => quick 13333317469 (by decide)) (takeCase (fun _ => quick 383953782971 (by decide)) (takeCase (fun _ => quick 28549888601965 (by decide)) (takeCase (fun _ => quick 2360918554424363 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [71] := branch (takeCase (fun _ => quick 6494686845085 (by decide)) (takeCase (fun _ => quick 351554653588283 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [71] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_6 : certified 478981299117295 469607307720768 [71] := branch (takeCase (fun _ => quick 22960301046491101 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 71] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [71] := branch (takeCase (fun _ => quick 6187465397 (by decide)) (takeCase (fun _ => quick 1784779498531 (by decide)) (takeCase (fun _ => quick 18816194554949 (by decide)) (takeCase (fun _ => quick 1900763236147987 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [71] := branch (takeCase (fun _ => quick 790823256683 (by decide)) (takeCase (fun _ => quick 3323032187053 (by decide)) (takeCase (fun _ => quick 2661749043567899 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [71] := branch (takeCase (fun _ => quick 108880790073131 (by decide)) (takeCase (fun _ => quick 8885120974647469 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5 : certified 355373221925735 349049517320448 [71] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 71] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [71] := branch (takeCase (fun _ => quick 50102554387 (by decide)) (takeCase (fun _ => quick 3336743951573 (by decide)) (takeCase (fun _ => quick 22737130476547 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [71] := branch (takeCase (fun _ => quick 3667514234509 (by decide)) (takeCase (fun _ => quick 114905512382219 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [71] := branch (takeCase (fun _ => quick 276402073503181 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 71] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [71] := branch (takeCase (fun _ => quick 13547048796773 (by decide)) (takeCase (fun _ => quick 227409603289843 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [71] := branch (takeCase (fun _ => quick 319256750633915 (by decide)) (takeCase (fun _ => quick 9632512096232245 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 71] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 71] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [71] := branch (takeCase (fun _ => quick 5916537117579029 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 71] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [31, 71] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 71] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_73 : safe 22569505205 22419210240 1 73 48 :=
  scan_sound 22569505205 22419210240 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(95,0),(3,0),(5,0),(659270300677,0),(3,0),(7,0),(552202899643,0),(3,0),(356937865607,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_169 : safe 22569505205 22419210240 1 169 48 :=
  scan_sound 22569505205 22419210240 1 169 [(13,0),(3,0),(322165225589,0),(5,0),(3,0),(27005637419,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(436038269999,0),(218572089937,0),(3,0),(867682507229,0),(842649006439,0),(3,0),(7,0),(5,0),(3,0),(11,0),(334526392843,0),(3,0),(5,0),(7,0),(3,0),(13,0),(469980947983,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(783417169919,0),(1030169135137,0),(3,0),(5,0),(13,0),(3,0),(294506164835,0),(11,0),(3,0),(297993967121,0),(7,0),(3,0),(287615371559,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_265 : safe 22569505205 22419210240 1 265 18 :=
  scan_sound 22569505205 22419210240 1 265 [(5,0),(3,0),(98979484949,0),(1150214608351,0),(3,0),(5,0),(1069778269453,0),(3,0),(1004765101241,0),(355,0),(3,0),(7,0),(17,0),(3,0),(221438982269,0),(5,0),(3,0),(13,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 22569505205 22419210240 1 := block (n:=114) (join z_1_3_1_1_11_73 (join z_1_3_1_1_11_169 z_1_3_1_1_11_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_73 : safe 22569505205 22419210240 2 73 48 :=
  scan_sound 22569505205 22419210240 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(62951242329601,0),(3,0),(5,0),(53756983156873,0),(3,0),(7,0),(95,0),(3,0),(56455480794145,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_169 : safe 22569505205 22419210240 2 169 48 :=
  scan_sound 22569505205 22419210240 2 169 [(13,0),(3,0),(69819663083497,0),(5,0),(3,0),(1020012015529,0),(905,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(57468793601425,0),(3,0),(95,0),(8125936937569,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(49945633525969,0),(3,0),(200479191791497,0),(112400401574137,0),(3,0),(8187785650945,0),(5,0),(3,0),(95,0),(212572472277553,0),(3,0),(5,0),(13,0),(3,0),(241518412670905,0),(11,0),(3,0),(49036560827665,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_265 : safe 22569505205 22419210240 2 265 18 :=
  scan_sound 22569505205 22419210240 2 265 [(5,0),(3,0),(65,0),(183551691849265,0),(3,0),(5,0),(95,0),(3,0),(307123985706145,0),(73844497595641,0),(3,0),(7,0),(17,0),(3,0),(136610935543417,0),(5,0),(3,0),(13,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 22569505205 22419210240 2 := block (n:=114) (join z_1_3_1_1_12_73 (join z_1_3_1_1_12_169 z_1_3_1_1_12_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_73 : safe 22569505205 22419210240 3 73 48 :=
  scan_sound 22569505205 22419210240 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(1235,0),(3,0),(5,0),(16316555731840477,0),(3,0),(7,0),(6967420369698403,0),(3,0),(15393250422181367,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_169 : safe 22569505205 22419210240 3 169 48 :=
  scan_sound 22569505205 22419210240 3 169 [(13,0),(3,0),(21063989466505133,0),(5,0),(3,0),(4295582340727859,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(25922577495069359,0),(10481605385560273,0),(3,0),(23766717938626277,0),(16284901225145239,0),(3,0),(7,0),(5,0),(3,0),(11,0),(31996698177756115,0),(3,0),(5,0),(7,0),(3,0),(13,0),(8130152850207823,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(41167025616096577,0),(3,0),(5,0),(13,0),(3,0),(10647083379041243,0),(11,0),(3,0),(5565713302287377,0),(7,0),(3,0),(59951752321679063,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_265 : safe 22569505205 22419210240 3 265 18 :=
  scan_sound 22569505205 22419210240 3 265 [(5,0),(3,0),(49125059042866829,0),(4139192376986815,0),(3,0),(5,0),(37886991183349237,0),(3,0),(65,0),(355,0),(3,0),(7,0),(17,0),(3,0),(99755486162309573,0),(5,0),(3,0),(13,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 22569505205 22419210240 3 := block (n:=114) (join z_1_3_1_1_13_73 (join z_1_3_1_1_13_169 z_1_3_1_1_13_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_73 : safe 22569505205 22419210240 4 73 18 :=
  scan_sound 22569505205 22419210240 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 22569505205 22419210240 4 := block (n:=18) z_1_3_1_1_14_73 (by decide)
private lemma b_1_3_1_1_15 : barrier 22569505205 22419210240 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 22569505205 22419210240 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 22569505205 22419210240 [] := by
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

private lemma row_1_3_1_1 : certified 317880355 311377920 [71] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 145858945511 (by decide)) (takeCase (fun _ => quick 9562586218849 (by decide)) (takeCase (fun _ => quick 968627605794071 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [71] := branch (takeCase (fun _ => quick 70751818447 (by decide)) (takeCase (fun _ => quick 5933901706553 (by decide)) (takeCase (fun _ => quick 402480960695935 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [71] := branch (takeCase (fun _ => quick 108637656324751 (by decide)) (takeCase (fun _ => quick 438413122651001 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [71] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 71] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [71] := branch (takeCase (fun _ => quick 40356913943 (by decide)) (takeCase (fun _ => quick 2813239676593 (by decide)) (takeCase (fun _ => quick 153712849403207 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [71] := branch (takeCase (fun _ => quick 2618238202889 (by decide)) (takeCase (fun _ => quick 130444924475503 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [71] := branch (takeCase (fun _ => quick 2712013766401097 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 71] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [71] := branch (takeCase (fun _ => quick 844115858689 (by decide)) (takeCase (fun _ => quick 67830508661879 (by decide)) (takeCase (fun _ => quick 5947508343290449 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [71] := branch (takeCase (fun _ => quick 30429803030239 (by decide)) (takeCase (fun _ => quick 4144463090652329 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 71] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [71] := branch (takeCase (fun _ => quick 11892190259879 (by decide)) (takeCase (fun _ => quick 2917304143200929 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [71] := branch (takeCase (fun _ => quick 444591865876601 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 71] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 71] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [31, 71] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 71] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [71] := branch (takeCase (fun _ => quick 252590803147 (by decide)) (takeCase (fun _ => quick 4910356719965 (by decide)) (takeCase (fun _ => quick 1386570465128251 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [71] := branch (takeCase (fun _ => quick 57529471957 (by decide)) (takeCase (fun _ => quick 602864392524995 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [71] := branch (takeCase (fun _ => quick 934898292876565 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 71] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [71] := branch (takeCase (fun _ => quick 7909912246637 (by decide)) (takeCase (fun _ => quick 130473312067499 (by decide)) (takeCase (fun _ => quick 33583566997060733 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [71] := branch (takeCase (fun _ => quick 251725335181043 (by decide)) (takeCase (fun _ => quick 5075041568953597 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 71] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [71] := branch (takeCase (fun _ => quick 17040006365467 (by decide)) (takeCase (fun _ => quick 2491459718526605 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [71] := branch (takeCase (fun _ => quick 657492954532741 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 71] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [71] := branch (takeCase (fun _ => quick 35285956015517 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 71] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [31, 71] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 71] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [71] := branch (takeCase (fun _ => quick 673311988585 (by decide)) (takeCase (fun _ => quick 67446540758735 (by decide)) (takeCase (fun _ => quick 348350144121145 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [71] := branch (takeCase (fun _ => quick 21444745337719 (by decide)) (takeCase (fun _ => quick 59650053172049 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 71] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [71] := branch (takeCase (fun _ => quick 28596619325567 (by decide)) (takeCase (fun _ => quick 2625512416778761 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [71] := branch (takeCase (fun _ => quick 559100200328609 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 71] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [71] := branch (takeCase (fun _ => quick 392746740886489 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 71] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 71] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 71] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [71] := branch (takeCase (fun _ => quick 77051229912595 (by decide)) (takeCase (fun _ => quick 5087286524677589 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [71] := branch (takeCase (fun _ => quick 3865295838889357 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 71] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [71] := branch (takeCase (fun _ => quick 950233515584357 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 71] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 71] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 71] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [71] := branch (takeCase (fun _ => quick 254512790014465 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 71] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 71] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 71] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 787103229135145 771008472557568 [71] := branch (takeCase (fun _ => quick 48285181543536667 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 71] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 71] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 71] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 71] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 71] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 71] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 71] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 71] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_73 : safe 812752265 809533440 1 73 48 :=
  scan_sound 812752265 809533440 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_169 : safe 812752265 809533440 1 169 48 :=
  scan_sound 812752265 809533440 1 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(41095065245,1),(7,0),(3,0),(22775036219,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_265 : safe 812752265 809533440 1 265 48 :=
  scan_sound 812752265 809533440 1 265 [(5,0),(3,0),(34039886033,0),(43749216403,1),(3,0),(5,0),(24459948649,0),(3,0),(29734132517,0),(355,0),(3,0),(7,0),(17,0),(3,0),(42391700249,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(6376906735,0),(3,0),(65,0),(49957056901,1),(3,0),(48869054945,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(46433271223,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(1349189735,0),(55593652033,1),(3,0),(19516680125,0),(5,0),(3,0),(51970511963,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_361 : safe 812752265 809533440 1 361 48 :=
  scan_sound 812752265 809533440 1 361 [(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(1132737673,0),(3,0),(13,0),(95,0),(3,0),(36468148451,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(61301704273,0),(3,0),(30053917517,0),(13,0),(3,0),(11,0),(52433855653,0),(3,0),(7,0),(5,0),(3,0),(8545735103,0),(64118739097,0),(3,0),(5,0),(7,0),(3,0),(20271617651,0),(155,0),(3,0),(19,0),(69953867083,0),(3,0),(64224544391,0),(5,0),(3,0),(12669683933,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_457 : safe 812752265 809533440 1 457 24 :=
  scan_sound 812752265 809533440 1 457 [(38908478773,0),(3,0),(12413640977,0),(29243773651,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(11085232643,0),(13,0),(3,0),(5,0),(40861523419,0),(3,0),(58440597143,0),(17,0),(3,0),(7,0),(31971086383,0),(3,0),(62817090059,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 812752265 809533440 1 := block (n:=216) (join (join z_2_1_1_1_11_73 z_2_1_1_1_11_169) (join z_2_1_1_1_11_265 (join z_2_1_1_1_11_361 z_2_1_1_1_11_457))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_73 : safe 812752265 809533440 2 73 48 :=
  scan_sound 812752265 809533440 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_169 : safe 812752265 809533440 2 169 48 :=
  scan_sound 812752265 809533440 2 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(6005219742109,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_265 : safe 812752265 809533440 2 265 48 :=
  scan_sound 812752265 809533440 2 265 [(5,0),(3,0),(65,0),(717314863165,0),(3,0),(5,0),(95,0),(3,0),(5547956596717,0),(1804716297829,0),(3,0),(7,0),(17,0),(3,0),(2728974154213,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1284004093525,0),(3,0),(95,0),(2734447513261,0),(3,0),(9710860189045,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(7258436181445,0),(3,0),(5,0),(18165590732413,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(16830015305965,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_361 : safe 812752265 809533440 2 361 48 :=
  scan_sound 812752265 809533440 2 361 [(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(1090657413925,0),(3,0),(20868774535837,0),(5,0),(3,0),(5519241848101,0),(17,0),(3,0),(5,0),(155,0),(3,0),(3475173074941,0),(13,0),(3,0),(11,0),(9366813293293,0),(3,0),(7,0),(5,0),(3,0),(65,0),(23804093528293,0),(3,0),(5,0),(7,0),(3,0),(23565720992893,0),(16819572005053,0),(3,0),(19,0),(155,0),(3,0),(23888856574885,0),(5,0),(3,0),(29287777588765,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_457 : safe 812752265 809533440 2 457 24 :=
  scan_sound 812752265 809533440 2 457 [(17333199060493,0),(3,0),(32423687497813,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(32164648809565,0),(13,0),(3,0),(5,0),(27822105898477,0),(3,0),(3289929375493,0),(17,0),(3,0),(7,0),(36519740509141,0),(3,0),(65,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 812752265 809533440 2 := block (n:=216) (join (join z_2_1_1_1_12_73 z_2_1_1_1_12_169) (join z_2_1_1_1_12_265 (join z_2_1_1_1_12_361 z_2_1_1_1_12_457))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_73 : safe 812752265 809533440 3 73 48 :=
  scan_sound 812752265 809533440 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_169 : safe 812752265 809533440 3 169 48 :=
  scan_sound 812752265 809533440 3 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(2227581977408669,0),(7,0),(3,0),(2503574550923051,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_265 : safe 812752265 809533440 3 265 48 :=
  scan_sound 812752265 809533440 3 265 [(5,0),(3,0),(3161572352452073,0),(325625194537459,0),(3,0),(5,0),(175132351165489,0),(3,0),(65,0),(355,0),(3,0),(7,0),(17,0),(3,0),(1886831915538881,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(718486951025941,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(3661653171962671,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(4197230599615679,0),(6336536248034233,0),(3,0),(6899202202901501,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_361 : safe 812752265 809533440 3 361 48 :=
  scan_sound 812752265 809533440 3 361 [(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(350042939402641,0),(3,0),(13,0),(95,0),(3,0),(4098222331179491,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(3393969727435369,0),(3,0),(8844179235326381,0),(13,0),(3,0),(11,0),(10380118911778933,0),(3,0),(7,0),(5,0),(3,0),(4491303277815623,0),(65,0),(3,0),(5,0),(7,0),(3,0),(2682554363267987,0),(155,0),(3,0),(19,0),(787678845027163,0),(3,0),(9637736331788831,0),(5,0),(3,0),(5440051319632733,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_457 : safe 812752265 809533440 3 457 24 :=
  scan_sound 812752265 809533440 3 457 [(8033915296914469,0),(3,0),(1655301733243049,0),(65,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(140588194621763,0),(13,0),(3,0),(5,0),(18692206906834699,0),(3,0),(19052772019959503,0),(17,0),(3,0),(7,0),(65,0),(3,0),(10420210402903451,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 812752265 809533440 3 := block (n:=216) (join (join z_2_1_1_1_13_73 z_2_1_1_1_13_169) (join z_2_1_1_1_13_265 (join z_2_1_1_1_13_361 z_2_1_1_1_13_457))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_73 : safe 812752265 809533440 4 73 48 :=
  scan_sound 812752265 809533440 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_169 : safe 812752265 809533440 4 169 21 :=
  scan_sound 812752265 809533440 4 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 812752265 809533440 4 := block (n:=69) (join z_2_1_1_1_14_73 z_2_1_1_1_14_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_73 : safe 812752265 809533440 5 73 7 :=
  scan_sound 812752265 809533440 5 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 812752265 809533440 5 := block (n:=7) z_2_1_1_1_15_73 (by decide)
private lemma b_2_1_1_1_16 : barrier 812752265 809533440 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 812752265 809533440 [] := by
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

private lemma row_2_1_1_1 : certified 11447215 11243520 [71] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 5716204283 (by decide)) (takeCase (fun _ => quick 611636497837 (by decide)) (takeCase (fun _ => quick 55353001820267 (by decide)) (takeCase (fun _ => quick 2297500944630973 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_73 : safe 25195320215 25120834560 1 73 48 :=
  scan_sound 25195320215 25120834560 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_169 : safe 25195320215 25120834560 1 169 48 :=
  scan_sound 25195320215 25120834560 1 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_265 : safe 25195320215 25120834560 1 265 48 :=
  scan_sound 25195320215 25120834560 1 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(1062846027449,0),(173451971743,0),(3,0),(893287079075,0),(5,0),(3,0),(1478402561093,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_361 : safe 25195320215 25120834560 1 361 48 :=
  scan_sound 25195320215 25120834560 1 361 [(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(1026448232023,0),(3,0),(13,0),(95,0),(3,0),(616630718141,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(341905462159,0),(3,0),(192029818643,0),(13,0),(3,0),(11,0),(1776131590843,0),(3,0),(7,0),(5,0),(3,0),(742937729633,0),(430750251079,0),(3,0),(5,0),(7,0),(3,0),(1230591135533,0),(155,0),(3,0),(19,0),(143729073493,0),(3,0),(1248564583577,0),(5,0),(3,0),(657379360643,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_457 : safe 25195320215 25120834560 1 457 48 :=
  scan_sound 25195320215 25120834560 1 457 [(1133512648747,0),(3,0),(390541371599,0),(580054845133,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(938110679453,0),(13,0),(3,0),(5,0),(530258123461,0),(3,0),(748679778953,0),(17,0),(3,0),(7,0),(1063217540593,0),(3,0),(1367279696021,0),(5,0),(3,0),(717288283583,0),(7,0),(3,0),(5,0),(11,0),(3,0),(2456294099819,0),(2114748816169,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(1754248813663,0),(3,0),(5,0),(1907077424353,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_553 : safe 25195320215 25120834560 1 553 48 :=
  scan_sound 25195320215 25120834560 1 553 [(7,0),(3,0),(155,0),(13,0),(3,0),(1990665165617,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(478808432131,0),(3,0),(7,0),(11,0),(3,0),(1496591578217,0),(19,0),(3,0),(40233254099,0),(5,0),(3,0),(1518143135093,0),(2583631535227,0),(3,0),(5,0),(95,0),(3,0),(13,0),(1342433725447,0),(3,0),(491234146379,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0),(576964751125,0),(3,0),(5,0),(7,0),(3,0),(2158845422915,0),(115,0),(3,0),(2555776714469,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_649 : safe 25195320215 25120834560 1 649 14 :=
  scan_sound 25195320215 25120834560 1 649 [(11,0),(3,0),(3050805805199,0),(5,0),(3,0),(275213888273,0),(2118273227767,0),(3,0),(5,0),(23,0),(3,0),(11,0),(2506101573859,0),(3,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 25195320215 25120834560 1 := block (n:=302) (join (join z_2_1_1_2_11_73 (join z_2_1_1_2_11_169 z_2_1_1_2_11_265)) (join (join z_2_1_1_2_11_361 z_2_1_1_2_11_457) (join z_2_1_1_2_11_553 z_2_1_1_2_11_649))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_73 : safe 25195320215 25120834560 2 73 48 :=
  scan_sound 25195320215 25120834560 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_169 : safe 25195320215 25120834560 2 169 48 :=
  scan_sound 25195320215 25120834560 2 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_265 : safe 25195320215 25120834560 2 265 48 :=
  scan_sound 25195320215 25120834560 2 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(146574811191667,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_361 : safe 25195320215 25120834560 2 361 48 :=
  scan_sound 25195320215 25120834560 2 361 [(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(297198176113723,0),(3,0),(475546997041603,0),(5,0),(3,0),(313381376849467,0),(17,0),(3,0),(5,0),(155,0),(3,0),(708044055801955,0),(13,0),(3,0),(11,0),(795187236683635,0),(3,0),(7,0),(5,0),(3,0),(65,0),(266668551339643,0),(3,0),(5,0),(7,0),(3,0),(401955815233507,0),(855506766432163,0),(3,0),(19,0),(4805,0),(3,0),(148314773994427,0),(5,0),(3,0),(961967087848003,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_457 : safe 25195320215 25120834560 2 457 48 :=
  scan_sound 25195320215 25120834560 2 457 [(635279714524243,0),(3,0),(234608200951051,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(10644213861379,0),(13,0),(3,0),(5,0),(599017179328627,0),(3,0),(374984755289179,0),(17,0),(3,0),(7,0),(258498186463627,0),(3,0),(65,0),(5,0),(3,0),(794237251081579,0),(7,0),(3,0),(5,0),(11,0),(3,0),(4805,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(989443914887083,0),(3,0),(5,0),(1310819573045035,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_553 : safe 25195320215 25120834560 2 553 48 :=
  scan_sound 25195320215 25120834560 2 553 [(7,0),(3,0),(1059844804644811,0),(13,0),(3,0),(155,0),(5,0),(3,0),(1437482892277171,0),(737049401879227,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(1249560457494427,0),(19,0),(3,0),(1579432262747107,0),(5,0),(3,0),(797343568896787,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(1774879340728315,0),(3,0),(4574905208467,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0),(1065280375335379,0),(3,0),(5,0),(7,0),(3,0),(858277757095363,0),(1618384108359787,0),(3,0),(869856581160499,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_649 : safe 25195320215 25120834560 2 649 14 :=
  scan_sound 25195320215 25120834560 2 649 [(11,0),(3,0),(16055,0),(5,0),(3,0),(65,0),(271548982664539,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1715419686982915,0),(3,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 25195320215 25120834560 2 := block (n:=302) (join (join z_2_1_1_2_12_73 (join z_2_1_1_2_12_169 z_2_1_1_2_12_265)) (join (join z_2_1_1_2_12_361 z_2_1_1_2_12_457) (join z_2_1_1_2_12_553 z_2_1_1_2_12_649))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_73 : safe 25195320215 25120834560 3 73 48 :=
  scan_sound 25195320215 25120834560 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_169 : safe 25195320215 25120834560 3 169 48 :=
  scan_sound 25195320215 25120834560 3 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_265 : safe 25195320215 25120834560 3 265 38 :=
  scan_sound 25195320215 25120834560 3 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 25195320215 25120834560 3 := block (n:=134) (join z_2_1_1_2_13_73 (join z_2_1_1_2_13_169 z_2_1_1_2_13_265)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_73 : safe 25195320215 25120834560 4 73 17 :=
  scan_sound 25195320215 25120834560 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 25195320215 25120834560 4 := block (n:=17) z_2_1_1_2_14_73 (by decide)
private lemma b_2_1_1_2_15 : barrier 25195320215 25120834560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 25195320215 25120834560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 25195320215 25120834560 [] := by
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

private lemma row_2_1_1_2 : certified 354863665 348900480 [71] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 69401941925 (by decide)) (takeCase (fun _ => quick 17177546651827 (by decide)) (takeCase (fun _ => quick 95677928836277 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [71] := branch (takeCase (fun _ => quick 2324546898307 (by decide)) (takeCase (fun _ => quick 108794219654117 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [71] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6 : certified 327724046764465 322227736456320 [71] := branch (takeCase (fun _ => quick 2791237580763715 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 71] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_73 : safe 18693302095 18652999680 1 73 48 :=
  scan_sound 18693302095 18652999680 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_169 : safe 18693302095 18652999680 1 169 48 :=
  scan_sound 18693302095 18652999680 1 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_265 : safe 18693302095 18652999680 1 265 48 :=
  scan_sound 18693302095 18652999680 1 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_361 : safe 18693302095 18652999680 1 361 48 :=
  scan_sound 18693302095 18652999680 1 361 [(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_457 : safe 18693302095 18652999680 1 457 48 :=
  scan_sound 18693302095 18652999680 1 457 [(0,0),(3,0),(0,0),(639423159461,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(923490876661,0),(13,0),(3,0),(5,0),(545402930909,0),(3,0),(1104333505921,0),(17,0),(3,0),(7,0),(1443151505321,0),(3,0),(657460705837,0),(5,0),(3,0),(401600129671,0),(7,0),(3,0),(5,0),(11,0),(3,0),(515911129555,0),(1301116223777,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(1969094724647,0),(3,0),(5,0),(1152257463065,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_553 : safe 18693302095 18652999680 1 553 48 :=
  scan_sound 18693302095 18652999680 1 553 [(7,0),(3,0),(155,0),(13,0),(3,0),(1781000289001,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(2101679009195,0),(3,0),(7,0),(11,0),(3,0),(1653500989537,0),(19,0),(3,0),(1843394443771,0),(5,0),(3,0),(1536670814221,0),(1944430851683,0),(3,0),(5,0),(95,0),(3,0),(13,0),(1666014075023,0),(3,0),(1882374825907,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0),(2230496689325,0),(3,0),(5,0),(7,0),(3,0),(657202463467,0),(115,0),(3,0),(1401217907197,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_649 : safe 18693302095 18652999680 1 649 48 :=
  scan_sound 18693302095 18652999680 1 649 [(11,0),(3,0),(2163405140695,0),(5,0),(3,0),(704534229961,0),(1842318077183,0),(3,0),(5,0),(23,0),(3,0),(11,0),(929689854347,0),(3,0),(209358799,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(1427594199401,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(355,0),(3,0),(23,0),(5,0),(3,0),(564176671141,0),(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(450949590503,0),(3,0),(11,0),(2672068670681,0),(3,0),(155,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_745 : safe 18693302095 18652999680 1 745 48 :=
  scan_sound 18693302095 18652999680 1 745 [(5,0),(3,0),(7,0),(1446290472005,0),(3,0),(5,0),(1751568379871,0),(3,0),(1880467444099,0),(7,0),(3,0),(13,0),(1346043112811,0),(3,0),(1786122413743,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(1509541960265,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1367151864691,0),(1376218743233,0),(3,0),(5,0),(19,0),(3,0),(2825768107807,0),(1559680847981,0),(3,0),(115,0),(354312458951,0),(3,0),(7,0),(5,0),(3,0),(936491713981,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_841 : safe 18693302095 18652999680 1 841 44 :=
  scan_sound 18693302095 18652999680 1 841 [(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(781457877695,0),(3,0),(65,0),(277662572081,0),(3,0),(1998244166773,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(293819808311,0),(3,0),(670957472155,0),(65,0),(3,0),(358196445613,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(2643164986529,0),(3,0),(95,0),(11,0),(3,0),(7,0),(115,0),(3,0),(13,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 18693302095 18652999680 1 := block (n:=428) (join (join (join z_2_1_2_1_11_73 z_2_1_2_1_11_169) (join z_2_1_2_1_11_265 z_2_1_2_1_11_361)) (join (join z_2_1_2_1_11_457 z_2_1_2_1_11_553) (join z_2_1_2_1_11_649 (join z_2_1_2_1_11_745 z_2_1_2_1_11_841)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_73 : safe 18693302095 18652999680 2 73 48 :=
  scan_sound 18693302095 18652999680 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_169 : safe 18693302095 18652999680 2 169 48 :=
  scan_sound 18693302095 18652999680 2 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_265 : safe 18693302095 18652999680 2 265 48 :=
  scan_sound 18693302095 18652999680 2 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_361 : safe 18693302095 18652999680 2 361 48 :=
  scan_sound 18693302095 18652999680 2 361 [(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_457 : safe 18693302095 18652999680 2 457 48 :=
  scan_sound 18693302095 18652999680 2 457 [(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(231429305570219,0),(13,0),(3,0),(5,0),(810159260381339,0),(3,0),(228368887979843,0),(17,0),(3,0),(7,0),(498486418103027,0),(3,0),(65,0),(5,0),(3,0),(696644159955923,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(805226549416979,0),(3,0),(5,0),(724425558746003,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_553 : safe 18693302095 18652999680 2 553 48 :=
  scan_sound 18693302095 18652999680 2 553 [(7,0),(3,0),(425310897727283,0),(13,0),(3,0),(155,0),(5,0),(3,0),(888034597742555,0),(795302899356323,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(1152211222502531,0),(19,0),(3,0),(92723426818187,0),(5,0),(3,0),(918059196037691,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(1185759398897123,0),(3,0),(109115686149563,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0),(1003434321514235,0),(3,0),(5,0),(7,0),(3,0),(264689663162219,0),(791009042647763,0),(3,0),(102897664605275,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_649 : safe 18693302095 18652999680 2 649 48 :=
  scan_sound 18693302095 18652999680 2 649 [(11,0),(3,0),(16055,0),(5,0),(3,0),(65,0),(620834023923779,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1668444403429547,0),(3,0),(221086356959843,0),(7,0),(3,0),(1738041939521987,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(425482329771347,0),(19,0),(3,0),(7,0),(683020165848227,0),(3,0),(23,0),(5,0),(3,0),(626886460248395,0),(7,0),(3,0),(5,0),(676231481240891,0),(3,0),(17,0),(95,0),(3,0),(11,0),(442816544602643,0),(3,0),(563831459366555,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_745 : safe 18693302095 18652999680 2 745 48 :=
  scan_sound 18693302095 18652999680 2 745 [(5,0),(3,0),(7,0),(834618782462987,0),(3,0),(5,0),(65,0),(3,0),(1610895818660699,0),(7,0),(3,0),(13,0),(155,0),(3,0),(330489648515363,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(1265763256900787,0),(3,0),(7,0),(13,0),(3,0),(1113697744422419,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(155,0),(3,0),(5,0),(19,0),(3,0),(1591932789477251,0),(131449842238331,0),(3,0),(1673607530463395,0),(999046792035923,0),(3,0),(7,0),(5,0),(3,0),(1172830281083099,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_841 : safe 18693302095 18652999680 2 841 44 :=
  scan_sound 18693302095 18652999680 2 841 [(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(2635380262362563,0),(3,0),(1927427981265179,0),(148143198029411,0),(3,0),(680930181174443,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(2847671735736755,0),(3,0),(95,0),(1469587918178291,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(669742224000515,0),(3,0),(770417397205451,0),(11,0),(3,0),(7,0),(1235,0),(3,0),(13,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 18693302095 18652999680 2 := block (n:=428) (join (join (join z_2_1_2_1_12_73 z_2_1_2_1_12_169) (join z_2_1_2_1_12_265 z_2_1_2_1_12_361)) (join (join z_2_1_2_1_12_457 z_2_1_2_1_12_553) (join z_2_1_2_1_12_649 (join z_2_1_2_1_12_745 z_2_1_2_1_12_841)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_73 : safe 18693302095 18652999680 3 73 48 :=
  scan_sound 18693302095 18652999680 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_169 : safe 18693302095 18652999680 3 169 48 :=
  scan_sound 18693302095 18652999680 3 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_265 : safe 18693302095 18652999680 3 265 48 :=
  scan_sound 18693302095 18652999680 3 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_361 : safe 18693302095 18652999680 3 361 3 :=
  scan_sound 18693302095 18652999680 3 361 [(19,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 18693302095 18652999680 3 := block (n:=147) (join (join z_2_1_2_1_13_73 z_2_1_2_1_13_169) (join z_2_1_2_1_13_265 z_2_1_2_1_13_361)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_73 : safe 18693302095 18652999680 4 73 20 :=
  scan_sound 18693302095 18652999680 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 18693302095 18652999680 4 := block (n:=20) z_2_1_2_1_14_73 (by decide)
private lemma b_2_1_2_1_15 : barrier 18693302095 18652999680 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 18693302095 18652999680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 18693302095 18652999680 [] := by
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

private lemma row_2_1_2_1 : certified 263285945 259069440 [71] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 1206665917 (by decide)) (takeCase (fun _ => quick 7623522776795 (by decide)) (takeCase (fun _ => quick 178805685134029 (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_73 : safe 579492364945 578825896320 1 73 48 :=
  scan_sound 579492364945 578825896320 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_169 : safe 579492364945 578825896320 1 169 48 :=
  scan_sound 579492364945 578825896320 1 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_265 : safe 579492364945 578825896320 1 265 48 :=
  scan_sound 579492364945 578825896320 1 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_361 : safe 579492364945 578825896320 1 361 48 :=
  scan_sound 579492364945 578825896320 1 361 [(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_457 : safe 579492364945 578825896320 1 457 48 :=
  scan_sound 579492364945 578825896320 1 457 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_553 : safe 579492364945 578825896320 1 553 48 :=
  scan_sound 579492364945 578825896320 1 553 [(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_649 : safe 579492364945 578825896320 1 649 48 :=
  scan_sound 579492364945 578825896320 1 649 [(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_745 : safe 579492364945 578825896320 1 745 48 :=
  scan_sound 579492364945 578825896320 1 745 [(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_841 : safe 579492364945 578825896320 1 841 48 :=
  scan_sound 579492364945 578825896320 1 841 [(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(24582082400489,0),(3,0),(62830926876421,0),(65,0),(3,0),(50177353260211,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(7181014892351,0),(3,0),(95,0),(11,0),(3,0),(7,0),(115,0),(3,0),(13,0),(5,0),(3,0),(155,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_937 : safe 579492364945 578825896320 1 937 48 :=
  scan_sound 579492364945 578825896320 1 937 [(101063866329773,0),(3,0),(25503524170153,0),(23,0),(3,0),(31865374097527,0),(13,0),(3,0),(3199637789533,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(5633107276835,0),(3,0),(18894164851711,0),(7,0),(3,0),(76613324534053,0),(11,0),(3,0),(91895883158227,0),(5,0),(3,0),(23,0),(155,0),(3,0),(5,0),(94475533168913,0),(3,0),(7,0),(17,0),(3,0),(19,0),(41270458498181,0),(3,0),(845,0),(5,0),(3,0),(109229388516751,0),(77642038977689,0),(3,0),(5,0),(13,0),(3,0),(45174020739811,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_1033 : safe 579492364945 578825896320 1 1033 48 :=
  scan_sound 579492364945 578825896320 1 1033 [(33436300945613,0),(3,0),(17,0),(65,0),(3,0),(7,0),(5,0),(3,0),(52263177871741,0),(109345994558447,0),(3,0),(5,0),(7,0),(3,0),(49569318617041,0),(95,0),(3,0),(11,0),(65467428871721,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(105756549985931,0),(3,0),(65,0),(96051417786929,0),(3,0),(77742280249741,0),(7,0),(3,0),(115,0),(5,0),(3,0),(31535311674721,0),(11,0),(3,0),(5,0),(65,0),(3,0),(19,0),(75460959970439,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_1129 : safe 579492364945 578825896320 1 1129 48 :=
  scan_sound 579492364945 578825896320 1 1129 [(91102786947821,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(75537835530571,0),(4791453492149,0),(3,0),(13,0),(19,0),(3,0),(114054482463295,0),(5,0),(3,0),(7,0),(5078838865175,0),(3,0),(5,0),(11,0),(3,0),(116403113030521,0),(7,0),(3,0),(44158320411463,0),(29,0),(3,0),(61740587946157,0),(5,0),(3,0),(11,0),(106631393364677,0),(3,0),(5,0),(17,0),(3,0),(7,0),(7985220561113,0),(3,0),(132011685442165,0),(23,0),(3,0),(100934930936611,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_1225 : safe 579492364945 578825896320 1 1225 48 :=
  scan_sound 579492364945 578825896320 1 1225 [(5,0),(3,0),(130203329523721,0),(29367867395003,0),(3,0),(5,0),(71467076578529,0),(3,0),(17,0),(11,0),(3,0),(29,0),(31210255248341,0),(3,0),(7,0),(5,0),(3,0),(61368418017631,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(355,0),(120391260815051,0),(3,0),(94961914876519,0),(5,0),(3,0),(148024956132301,0),(95,0),(3,0),(5,0),(102574018237157,0),(3,0),(155,0),(37112912712851,0),(3,0),(107937965109487,0),(7,0),(3,0),(13,0),(5,0),(3,0),(1750959300931,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_1321 : safe 579492364945 578825896320 1 1321 48 :=
  scan_sound 579492364945 578825896320 1 1321 [(44191275858221,0),(3,0),(5,0),(6121858086875,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(73137225025957,0),(29,0),(3,0),(95,0),(37,0),(3,0),(58741258661305,0),(5,0),(3,0),(7,0),(53990834222225,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(81096031898291,0),(3,0),(23,0),(5,0),(3,0),(687689525941,0),(17,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_1417 : safe 579492364945 578825896320 1 1417 48 :=
  scan_sound 579492364945 578825896320 1 1417 [(13,0),(3,0),(7,0),(149789403378683,0),(3,0),(5644830199831,0),(65,0),(3,0),(41240678629117,0),(5,0),(3,0),(2705478089131,0),(11,0),(3,0),(5,0),(17205729768131,0),(3,0),(39357129188767,0),(38043640763561,0),(3,0),(31,0),(109127922750071,0),(3,0),(7,0),(5,0),(3,0),(13,0),(115,0),(3,0),(5,0),(7,0),(3,0),(1235,0),(77379069493247,0),(3,0),(155,0),(90717450713381,0),(3,0),(96828229043425,0),(5,0),(3,0),(134819710732591,0),(19,0),(3,0),(5,0),(11,0),(3,0),(24702343229827,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_1513 : safe 579492364945 578825896320 1 1513 48 :=
  scan_sound 579492364945 578825896320 1 1513 [(17,0),(3,0),(37,0),(7,0),(3,0),(145299058012471,0),(5,0),(3,0),(11,0),(70530861733775,0),(3,0),(5,0),(29,0),(3,0),(23,0),(143171141198051,0),(3,0),(7,0),(155,0),(3,0),(68904955368421,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(134772683988779,0),(3,0),(51532821646279,0),(11,0),(3,0),(19,0),(35560218423071,0),(3,0),(62042384274139,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(15945004310105,0),(3,0),(80107913268469,0),(7,0),(3,0),(52913835753379,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_1609 : safe 579492364945 578825896320 1 1609 48 :=
  scan_sound 579492364945 578825896320 1 1609 [(115,0),(3,0),(134441483046025,0),(5,0),(3,0),(142991805144151,0),(142355605369697,0),(3,0),(5,0),(88043154333359,0),(3,0),(7,0),(23,0),(3,0),(65,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(64926589888925,0),(3,0),(11,0),(65,0),(3,0),(102214889331943,0),(9802237942001,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(156299813167481,0),(3,0),(64529434651669,0),(156649570379591,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_1705 : safe 579492364945 578825896320 1 1705 17 :=
  scan_sound 579492364945 578825896320 1 1705 [(5,0),(3,0),(95,0),(29,0),(3,0),(5,0),(17,0),(3,0),(163142129322589,0),(101023696425935,0),(3,0),(11,0),(7,0),(3,0),(160816872121009,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_2_2_11 : barrier 579492364945 578825896320 1 := block (n:=833) (join (join (join (join z_2_1_2_2_11_73 z_2_1_2_2_11_169) (join z_2_1_2_2_11_265 z_2_1_2_2_11_361)) (join (join z_2_1_2_2_11_457 z_2_1_2_2_11_553) (join z_2_1_2_2_11_649 (join z_2_1_2_2_11_745 z_2_1_2_2_11_841)))) (join (join (join z_2_1_2_2_11_937 z_2_1_2_2_11_1033) (join z_2_1_2_2_11_1129 z_2_1_2_2_11_1225)) (join (join z_2_1_2_2_11_1321 z_2_1_2_2_11_1417) (join z_2_1_2_2_11_1513 (join z_2_1_2_2_11_1609 z_2_1_2_2_11_1705))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_73 : safe 579492364945 578825896320 2 73 48 :=
  scan_sound 579492364945 578825896320 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_169 : safe 579492364945 578825896320 2 169 48 :=
  scan_sound 579492364945 578825896320 2 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_265 : safe 579492364945 578825896320 2 265 48 :=
  scan_sound 579492364945 578825896320 2 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_361 : safe 579492364945 578825896320 2 361 48 :=
  scan_sound 579492364945 578825896320 2 361 [(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_457 : safe 579492364945 578825896320 2 457 48 :=
  scan_sound 579492364945 578825896320 2 457 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_553 : safe 579492364945 578825896320 2 553 48 :=
  scan_sound 579492364945 578825896320 2 553 [(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_649 : safe 579492364945 578825896320 2 649 48 :=
  scan_sound 579492364945 578825896320 2 649 [(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_745 : safe 579492364945 578825896320 2 745 44 :=
  scan_sound 579492364945 578825896320 2 745 [(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_2_2_12 : barrier 579492364945 578825896320 2 := block (n:=380) (join (join (join z_2_1_2_2_12_73 z_2_1_2_2_12_169) (join z_2_1_2_2_12_265 z_2_1_2_2_12_361)) (join (join z_2_1_2_2_12_457 z_2_1_2_2_12_553) (join z_2_1_2_2_12_649 z_2_1_2_2_12_745))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_13_73 : safe 579492364945 578825896320 3 73 41 :=
  scan_sound 579492364945 578825896320 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_2_2_13 : barrier 579492364945 578825896320 3 := block (n:=41) z_2_1_2_2_13_73 (by decide)
private lemma b_2_1_2_2_14 : barrier 579492364945 578825896320 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_2_15 : barrier 579492364945 578825896320 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_2_16 : barrier 579492364945 578825896320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_2_1 : certified 579492364945 578825896320 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_1_2_2_11
  · exact b_2_1_2_2_12
  · exact b_2_1_2_2_13
  · exact b_2_1_2_2_14
  · exact b_2_1_2_2_15
  · exact b_2_1_2_2_16

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [71] := branch (takeCase row_2_1_2_2_1 (takeCase (fun _ => quick 4213992810835 (by decide)) (takeCase (fun _ => quick 290961735148997 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [71] := branch (takeCase (fun _ => quick 71547189308789 (by decide)) (takeCase (fun _ => quick 7681695183328339 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [71] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 71] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [71] := branch (takeCase (fun _ => quick 66398758093 (by decide)) (takeCase (fun _ => quick 1839130677323 (by decide)) (takeCase (fun _ => quick 381702661682653 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [71] := branch (takeCase (fun _ => quick 2547306870163 (by decide)) (takeCase (fun _ => quick 164528890989653 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [71] := branch (takeCase (fun _ => quick 1057448378078803 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 71] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [71] := branch (takeCase (fun _ => quick 492364844219 (by decide)) (takeCase (fun _ => quick 108347230235629 (by decide)) (takeCase (fun _ => quick 4478219302673963 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [71] := branch (takeCase (fun _ => quick 43028305750373 (by decide)) (takeCase (fun _ => quick 3298444642097923 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 71] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 71] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [71] := branch (takeCase (fun _ => quick 67648728749579 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 71] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [31, 71] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 71] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_73 : safe 15442293035 15421612032 1 73 48 :=
  scan_sound 15442293035 15421612032 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_169 : safe 15442293035 15421612032 1 169 48 :=
  scan_sound 15442293035 15421612032 1 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_265 : safe 15442293035 15421612032 1 265 48 :=
  scan_sound 15442293035 15421612032 1 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_361 : safe 15442293035 15421612032 1 361 48 :=
  scan_sound 15442293035 15421612032 1 361 [(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_457 : safe 15442293035 15421612032 1 457 48 :=
  scan_sound 15442293035 15421612032 1 457 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_553 : safe 15442293035 15421612032 1 553 48 :=
  scan_sound 15442293035 15421612032 1 553 [(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_649 : safe 15442293035 15421612032 1 649 48 :=
  scan_sound 15442293035 15421612032 1 649 [(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_745 : safe 15442293035 15421612032 1 745 48 :=
  scan_sound 15442293035 15421612032 1 745 [(5,0),(3,0),(7,0),(6190515384673,0),(3,0),(5,0),(6035148061171,0),(3,0),(7785929141447,0),(7,0),(3,0),(13,0),(2095996628623,0),(3,0),(6697150255235,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(9651559078165,0),(3,0),(7,0),(13,0),(3,0),(19,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1711342401527,0),(6317214279469,0),(3,0),(5,0),(19,0),(3,0),(1052821821491,0),(10779183089257,0),(3,0),(23,0),(1199482394299,0),(3,0),(7,0),(5,0),(3,0),(113098881401,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_841 : safe 15442293035 15421612032 1 841 48 :=
  scan_sound 15442293035 15421612032 1 841 [(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(13082355084115,0),(3,0),(13,0),(297033007837,0),(3,0),(9099163010513,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(9821703799147,0),(3,0),(8422039047935,0),(13,0),(3,0),(3370866228905,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(11958075259021,0),(3,0),(19,0),(11,0),(3,0),(7,0),(115,0),(3,0),(13,0),(5,0),(3,0),(155,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_937 : safe 15442293035 15421612032 1 937 48 :=
  scan_sound 15442293035 15421612032 1 937 [(8150726027383,0),(3,0),(11034877141931,0),(23,0),(3,0),(9134496844469,0),(13,0),(3,0),(11856954969479,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(8707055720953,0),(3,0),(3311772137165,0),(7,0),(3,0),(895795994975,0),(11,0),(3,0),(11706886926089,0),(5,0),(3,0),(23,0),(31,0),(3,0),(5,0),(5976146137699,0),(3,0),(7,0),(17,0),(3,0),(19,0),(1102332712831,0),(3,0),(169,0),(5,0),(3,0),(1676567600765,0),(14743016555899,0),(3,0),(5,0),(13,0),(3,0),(3581778598457,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_1033 : safe 15442293035 15421612032 1 1033 48 :=
  scan_sound 15442293035 15421612032 1 1033 [(15680824260823,0),(3,0),(17,0),(65,0),(3,0),(7,0),(5,0),(3,0),(1526652129767,0),(1177164232093,0),(3,0),(5,0),(7,0),(3,0),(15586715588771,0),(19,0),(3,0),(11,0),(3076460857387,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(1018891162801,0),(3,0),(13,0),(2065410301891,0),(3,0),(12095113392407,0),(7,0),(3,0),(23,0),(5,0),(3,0),(2041619113043,0),(11,0),(3,0),(5,0),(13,0),(3,0),(19,0),(10508572771813,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_1129 : safe 15442293035 15421612032 1 1129 48 :=
  scan_sound 15442293035 15421612032 1 1129 [(1082559611191,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(12348129648881,0),(13666986366991,0),(3,0),(13,0),(19,0),(3,0),(12831749878157,0),(5,0),(3,0),(7,0),(6633756558997,0),(3,0),(5,0),(11,0),(3,0),(2274577443611,0),(7,0),(3,0),(9121500909605,0),(29,0),(3,0),(12912931359095,0),(5,0),(3,0),(11,0),(8982813586495,0),(3,0),(5,0),(17,0),(3,0),(7,0),(14867032183867,0),(3,0),(11715952632911,0),(23,0),(3,0),(1126812310265,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_1225 : safe 15442293035 15421612032 1 1225 48 :=
  scan_sound 15442293035 15421612032 1 1225 [(5,0),(3,0),(3643704689099,0),(12117115743553,0),(3,0),(5,0),(17217887625427,0),(3,0),(17,0),(11,0),(3,0),(29,0),(972031377007,0),(3,0),(7,0),(5,0),(3,0),(286298745581,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(71,0),(3750490839409,0),(3,0),(3342716152709,0),(5,0),(3,0),(3849529285079,0),(19,0),(3,0),(5,0),(10937847305887,0),(3,0),(31,0),(12844806838345,0),(3,0),(16529148677789,0),(7,0),(3,0),(13,0),(5,0),(3,0),(2689709786969,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_1321 : safe 15442293035 15421612032 1 1321 48 :=
  scan_sound 15442293035 15421612032 1 1321 [(11339461720567,0),(3,0),(5,0),(11674137655201,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(16606425258719,0),(29,0),(3,0),(19,0),(37,0),(3,0),(17510651349467,0),(5,0),(3,0),(7,0),(14284556261347,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(303637659817,0),(3,0),(23,0),(5,0),(3,0),(2165779351823,0),(17,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_1417 : safe 15442293035 15421612032 1 1417 38 :=
  scan_sound 15442293035 15421612032 1 1417 [(13,0),(3,0),(7,0),(19003685669377,0),(3,0),(10767517044629,0),(65,0),(3,0),(11579220546407,0),(5,0),(3,0),(43307516945,0),(11,0),(3,0),(5,0),(15906077132761,0),(3,0),(5452906124717,0),(8402741278123,0),(3,0),(31,0),(1116413205685,0),(3,0),(7,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(7,0),(3,0),(247,0),(11409133725901,0),(3,0),(31,0),(2130285462367,0),(3,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 15442293035 15421612032 1 := block (n:=710) (join (join (join z_2_2_1_1_11_73 (join z_2_2_1_1_11_169 z_2_2_1_1_11_265)) (join (join z_2_2_1_1_11_361 z_2_2_1_1_11_457) (join z_2_2_1_1_11_553 z_2_2_1_1_11_649))) (join (join (join z_2_2_1_1_11_745 z_2_2_1_1_11_841) (join z_2_2_1_1_11_937 z_2_2_1_1_11_1033)) (join (join z_2_2_1_1_11_1129 z_2_2_1_1_11_1225) (join z_2_2_1_1_11_1321 z_2_2_1_1_11_1417)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_73 : safe 15442293035 15421612032 2 73 48 :=
  scan_sound 15442293035 15421612032 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_169 : safe 15442293035 15421612032 2 169 48 :=
  scan_sound 15442293035 15421612032 2 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_265 : safe 15442293035 15421612032 2 265 48 :=
  scan_sound 15442293035 15421612032 2 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_361 : safe 15442293035 15421612032 2 361 48 :=
  scan_sound 15442293035 15421612032 2 361 [(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_457 : safe 15442293035 15421612032 2 457 48 :=
  scan_sound 15442293035 15421612032 2 457 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_553 : safe 15442293035 15421612032 2 553 48 :=
  scan_sound 15442293035 15421612032 2 553 [(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_649 : safe 15442293035 15421612032 2 649 48 :=
  scan_sound 15442293035 15421612032 2 649 [(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_745 : safe 15442293035 15421612032 2 745 48 :=
  scan_sound 15442293035 15421612032 2 745 [(5,0),(3,0),(7,0),(7848674106740911,0),(3,0),(5,0),(13,0),(3,0),(6169590696082879,0),(7,0),(3,0),(13,0),(31,0),(3,0),(3731646591822823,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(3885652154069047,0),(3,0),(7,0),(13,0),(3,0),(7919288114814487,0),(17,0),(3,0),(11,0),(5,0),(3,0),(247,0),(31,0),(3,0),(5,0),(19,0),(3,0),(8166673587491527,0),(8151707748455263,0),(3,0),(6106133669240167,0),(5707524842963287,0),(3,0),(7,0),(5,0),(3,0),(1666470081641791,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_841 : safe 15442293035 15421612032 2 841 48 :=
  scan_sound 15442293035 15421612032 2 841 [(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(4425495228146695,0),(3,0),(10307016632137855,0),(4986959953592359,0),(3,0),(8667305770292431,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(3720305727961399,0),(3,0),(19,0),(1400112029903479,0),(3,0),(13,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(5378491798787911,0),(3,0),(6261093307618159,0),(11,0),(3,0),(7,0),(247,0),(3,0),(13,0),(5,0),(3,0),(6534580487660239,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_937 : safe 15442293035 15421612032 2 937 48 :=
  scan_sound 15442293035 15421612032 2 937 [(2399217613250335,0),(3,0),(703275027378103,0),(23,0),(3,0),(5279619971826679,0),(13,0),(3,0),(4354738621045567,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(12120647515116607,0),(3,0),(13,0),(7,0),(3,0),(4421268345941551,0),(11,0),(3,0),(2793531958437919,0),(5,0),(3,0),(23,0),(169,0),(3,0),(5,0),(403,0),(3,0),(7,0),(17,0),(3,0),(19,0),(8831587267494511,0),(3,0),(11448813325283911,0),(5,0),(3,0),(475629313189351,0),(8810534371220695,0),(3,0),(5,0),(13,0),(3,0),(8916393337577407,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_1033 : safe 15442293035 15421612032 2 1033 48 :=
  scan_sound 15442293035 15421612032 2 1033 [(19,0),(3,0),(17,0),(13880361968415343,0),(3,0),(7,0),(5,0),(3,0),(13,0),(13955622107936935,0),(3,0),(5,0),(7,0),(3,0),(16149103217625895,0),(13376787997675903,0),(3,0),(11,0),(13,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(7201668234717967,0),(3,0),(6786818868203095,0),(1963726656792679,0),(3,0),(11502926295583327,0),(7,0),(3,0),(6676669367751151,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(5803114185377431,0),(3,0),(19,0),(15983328573483799,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_1129 : safe 15442293035 15421612032 2 1129 48 :=
  scan_sound 15442293035 15421612032 2 1129 [(16070976231531679,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(361,0),(13,0),(3,0),(13,0),(19,0),(3,0),(12265296794316103,0),(5,0),(3,0),(7,0),(9625540896377143,0),(3,0),(5,0),(11,0),(3,0),(16634808358565143,0),(7,0),(3,0),(14774649559170199,0),(29,0),(3,0),(13661075377418527,0),(5,0),(3,0),(11,0),(21743420359615471,0),(3,0),(5,0),(17,0),(3,0),(7,0),(5525837938604119,0),(3,0),(10517201381195023,0),(23,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_1225 : safe 15442293035 15421612032 2 1225 48 :=
  scan_sound 15442293035 15421612032 2 1225 [(5,0),(3,0),(17046152001724663,0),(13,0),(3,0),(5,0),(10840836652720903,0),(3,0),(17,0),(11,0),(3,0),(29,0),(2196600387009871,0),(3,0),(7,0),(5,0),(3,0),(20227264782293383,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(13,0),(24994156472578447,0),(3,0),(13,0),(5,0),(3,0),(20743900861800415,0),(10858064344389703,0),(3,0),(5,0),(18451459683655855,0),(3,0),(2706564232338823,0),(247,0),(3,0),(31,0),(7,0),(3,0),(13,0),(5,0),(3,0),(16488959799377791,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_1321 : safe 15442293035 15421612032 2 1321 48 :=
  scan_sound 15442293035 15421612032 2 1321 [(22453216262318623,0),(3,0),(5,0),(31,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(13,0),(29,0),(3,0),(13245291702951199,0),(37,0),(3,0),(23425738102456471,0),(5,0),(3,0),(7,0),(13,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(10019131420685023,0),(3,0),(23,0),(5,0),(3,0),(4497894491944591,0),(17,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_1417 : safe 15442293035 15421612032 2 1417 38 :=
  scan_sound 15442293035 15421612032 2 1417 [(13,0),(3,0),(7,0),(13635796633579375,0),(3,0),(27153431847841591,0),(13708358364287623,0),(3,0),(13,0),(5,0),(3,0),(13,0),(11,0),(3,0),(5,0),(4170604626679423,0),(3,0),(589,0),(219437236609975,0),(3,0),(31,0),(13,0),(3,0),(7,0),(5,0),(3,0),(13,0),(31001665610758159,0),(3,0),(5,0),(7,0),(3,0),(7540592959305055,0),(31077052751861959,0),(3,0),(513291318636271,0),(19,0),(3,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 15442293035 15421612032 2 := block (n:=710) (join (join (join z_2_2_1_1_12_73 (join z_2_2_1_1_12_169 z_2_2_1_1_12_265)) (join (join z_2_2_1_1_12_361 z_2_2_1_1_12_457) (join z_2_2_1_1_12_553 z_2_2_1_1_12_649))) (join (join (join z_2_2_1_1_12_745 z_2_2_1_1_12_841) (join z_2_2_1_1_12_937 z_2_2_1_1_12_1033)) (join (join z_2_2_1_1_12_1129 z_2_2_1_1_12_1225) (join z_2_2_1_1_12_1321 z_2_2_1_1_12_1417)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_73 : safe 15442293035 15421612032 3 73 48 :=
  scan_sound 15442293035 15421612032 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_169 : safe 15442293035 15421612032 3 169 48 :=
  scan_sound 15442293035 15421612032 3 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_265 : safe 15442293035 15421612032 3 265 48 :=
  scan_sound 15442293035 15421612032 3 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_361 : safe 15442293035 15421612032 3 361 12 :=
  scan_sound 15442293035 15421612032 3 361 [(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 15442293035 15421612032 3 := block (n:=156) (join (join z_2_2_1_1_13_73 z_2_2_1_1_13_169) (join z_2_2_1_1_13_265 z_2_2_1_1_13_361)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_73 : safe 15442293035 15421612032 4 73 22 :=
  scan_sound 15442293035 15421612032 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 15442293035 15421612032 4 := block (n:=22) z_2_2_1_1_14_73 (by decide)
private lemma b_2_2_1_1_15 : barrier 15442293035 15421612032 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 15442293035 15421612032 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 15442293035 15421612032 [] := by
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

private lemma row_2_2_1_1 : certified 217497085 214189056 [71] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 658539801209 (by decide)) (takeCase (fun _ => quick 6766942942015 (by decide)) (takeCase (fun _ => quick 164742849697097 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [71] := branch (takeCase (fun _ => quick 35423443345 (by decide)) (takeCase (fun _ => quick 23513947987559 (by decide)) (takeCase (fun _ => quick 1329826242413281 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [71] := branch (takeCase (fun _ => quick 53082118616785 (by decide)) (takeCase (fun _ => quick 2868794793612551 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [71] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 71] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 71] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 71] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 71] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 71] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 71] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 71] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [71] := branch (takeCase (fun _ => quick 4960173589 (by decide)) (takeCase (fun _ => quick 1256887630019 (by decide)) (takeCase (fun _ => quick 260970631437733 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [71] := branch (takeCase (fun _ => quick 477904206667 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [71] := branch (takeCase (fun _ => quick 612288623284747 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 71] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 71] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 71] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 71] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 71] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 71] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [71] := branch (takeCase (fun _ => quick 4192513064503 (by decide)) (takeCase (fun _ => quick 299217675506321 (by decide)) (takeCase (fun _ => quick 11152133574873703 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [71] := branch (takeCase (fun _ => quick 147221674569193 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 71] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 71] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 71] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 71] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 71] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [71] := branch (takeCase (fun _ => quick 8198553114061 (by decide)) (takeCase (fun _ => quick 877408951756619 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [71] := branch (takeCase (fun _ => quick 325106424607891 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 71] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 71] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 789168815681935 778748569804800 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 71] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 71] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 71] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [71] := branch (takeCase (fun _ => quick 1644217339391647 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_2 : certified 878677566042835 866311884573984 [71] := branch (takeCase (fun _ => quick 15268248565415041 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 71] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 651922065128555 643263473876352 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 71] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 71] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 71] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 538544314671415 530430640865280 [71] := branch (takeCase (fun _ => quick 1361641006334149 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 71] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 71] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 71] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 71] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 71] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 71] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 71] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 71] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_73 : safe 10565779445 10528358400 1 73 48 :=
  scan_sound 10565779445 10528358400 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_169 : safe 10565779445 10528358400 1 169 48 :=
  scan_sound 10565779445 10528358400 1 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_265 : safe 10565779445 10528358400 1 265 48 :=
  scan_sound 10565779445 10528358400 1 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(355,0),(3,0),(7,0),(17,0),(3,0),(421041406013,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(370921055467,0),(3,0),(65,0),(457886507353,0),(3,0),(534356162597,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(578767519699,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(335275536707,0),(419789294341,0),(3,0),(312433175153,0),(5,0),(3,0),(245448991751,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_361 : safe 10565779445 10528358400 1 361 48 :=
  scan_sound 10565779445 10528358400 1 361 [(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(466618362733,0),(3,0),(13,0),(95,0),(3,0),(717484638383,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(585477868117,0),(3,0),(813225467969,0),(13,0),(3,0),(11,0),(306671614201,0),(3,0),(7,0),(5,0),(3,0),(368301922811,0),(722785903549,0),(3,0),(5,0),(7,0),(3,0),(360627146879,0),(155,0),(3,0),(19,0),(618592949431,0),(3,0),(364433631203,0),(5,0),(3,0),(100017383441,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_457 : safe 10565779445 10528358400 1 457 48 :=
  scan_sound 10565779445 10528358400 1 457 [(187082565577,0),(3,0),(662026231829,0),(175835268703,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(866565525071,0),(13,0),(3,0),(5,0),(1024865727367,0),(3,0),(113384926259,0),(17,0),(3,0),(7,0),(166373672491,0),(3,0),(406662841463,0),(5,0),(3,0),(163311878501,0),(7,0),(3,0),(5,0),(11,0),(3,0),(17957091209,0),(684923338003,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(126352245829,0),(3,0),(5,0),(1109804725627,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_553 : safe 10565779445 10528358400 1 553 6 :=
  scan_sound 10565779445 10528358400 1 553 [(7,0),(3,0),(155,0),(13,0),(3,0),(387918838763,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 10565779445 10528358400 1 := block (n:=246) (join (join z_3_1_1_1_11_73 (join z_3_1_1_1_11_169 z_3_1_1_1_11_265)) (join z_3_1_1_1_11_361 (join z_3_1_1_1_11_457 z_3_1_1_1_11_553))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_73 : safe 10565779445 10528358400 2 73 48 :=
  scan_sound 10565779445 10528358400 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_169 : safe 10565779445 10528358400 2 169 48 :=
  scan_sound 10565779445 10528358400 2 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_265 : safe 10565779445 10528358400 2 265 48 :=
  scan_sound 10565779445 10528358400 2 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23867312773561,0),(3,0),(7,0),(17,0),(3,0),(179722764292921,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(71105090534761,0),(3,0),(95,0),(201670560203041,0),(3,0),(78058901631241,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(220880600690329,0),(3,0),(5,0),(134656379968561,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(113501425615969,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_361 : safe 10565779445 10528358400 2 361 48 :=
  scan_sound 10565779445 10528358400 2 361 [(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(37447526562169,0),(3,0),(307659368855761,0),(5,0),(3,0),(302336045046649,0),(17,0),(3,0),(5,0),(155,0),(3,0),(21353449561009,0),(13,0),(3,0),(11,0),(51779968077409,0),(3,0),(7,0),(5,0),(3,0),(65,0),(260557350456889,0),(3,0),(5,0),(7,0),(3,0),(124575842050609,0),(297560341438321,0),(3,0),(19,0),(155,0),(3,0),(170919452515321,0),(5,0),(3,0),(33082439899729,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_457 : safe 10565779445 10528358400 2 457 48 :=
  scan_sound 10565779445 10528358400 2 457 [(81317459473921,0),(3,0),(322295155158889,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(105701718253969,0),(13,0),(3,0),(5,0),(428781390630241,0),(3,0),(488753830044889,0),(17,0),(3,0),(7,0),(310422397976809,0),(3,0),(65,0),(5,0),(3,0),(88701698999689,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(142623358726729,0),(3,0),(5,0),(10603196569801,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_553 : safe 10565779445 10528358400 2 553 6 :=
  scan_sound 10565779445 10528358400 2 553 [(7,0),(3,0),(521821278949801,0),(13,0),(3,0),(155,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 10565779445 10528358400 2 := block (n:=246) (join (join z_3_1_1_1_12_73 (join z_3_1_1_1_12_169 z_3_1_1_1_12_265)) (join z_3_1_1_1_12_361 (join z_3_1_1_1_12_457 z_3_1_1_1_12_553))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_73 : safe 10565779445 10528358400 3 73 48 :=
  scan_sound 10565779445 10528358400 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_169 : safe 10565779445 10528358400 3 169 48 :=
  scan_sound 10565779445 10528358400 3 169 [(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_265 : safe 10565779445 10528358400 3 265 48 :=
  scan_sound 10565779445 10528358400 3 265 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(355,0),(3,0),(7,0),(17,0),(3,0),(28606410875740037,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(60474386223040297,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(57847665201628459,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(62762030341343483,0),(41581455403080541,0),(3,0),(84778902114410417,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_361 : safe 10565779445 10528358400 3 361 31 :=
  scan_sound 10565779445 10528358400 3 361 [(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(35220366972758677,0),(3,0),(13,0),(95,0),(3,0),(79708241626009007,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(49812616420067533,0),(3,0),(109163726103504929,0),(13,0),(3,0),(11,0),(99459754678976521,0),(3,0),(7,0),(5,0),(3,0),(30585310611282851,0),(65,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 10565779445 10528358400 3 := block (n:=175) (join (join z_3_1_1_1_13_73 z_3_1_1_1_13_169) (join z_3_1_1_1_13_265 z_3_1_1_1_13_361)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_73 : safe 10565779445 10528358400 4 73 27 :=
  scan_sound 10565779445 10528358400 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 10565779445 10528358400 4 := block (n:=27) z_3_1_1_1_14_73 (by decide)
private lemma b_3_1_1_1_15 : barrier 10565779445 10528358400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 10565779445 10528358400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 10565779445 10528358400 [] := by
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

private lemma row_3_1_1_1 : certified 148813795 146227200 [71] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 22289542439 (by decide)) (takeCase (fun _ => quick 6326537583649 (by decide)) (takeCase (fun _ => quick 628609657797719 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [71] := branch (takeCase (fun _ => quick 25393736719 (by decide)) (takeCase (fun _ => quick 2802633939449 (by decide)) (takeCase (fun _ => quick 222482558475199 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [71] := branch (takeCase (fun _ => quick 15242402382799 (by decide)) (takeCase (fun _ => quick 4000449146227769 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [71] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 71] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [71] := branch (takeCase (fun _ => quick 4297765463 (by decide)) (takeCase (fun _ => quick 1814585601393 (by decide)) (takeCase (fun _ => quick 154218617704583 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [71] := branch (takeCase (fun _ => quick 1459193033 (by decide)) (takeCase (fun _ => quick 23120921685103 (by decide)) (takeCase (fun _ => quick 4402372752335513 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [71] := branch (takeCase (fun _ => quick 1283873196725513 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 71] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [71] := branch (takeCase (fun _ => quick 276750813121 (by decide)) (takeCase (fun _ => quick 54027145626551 (by decide)) (takeCase (fun _ => quick 228503886481681 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [71] := branch (takeCase (fun _ => quick 9733479644191 (by decide)) (takeCase (fun _ => quick 1008929326812521 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 71] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [71] := branch (takeCase (fun _ => quick 23423004820967 (by decide)) (takeCase (fun _ => quick 1816818804419937 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [71] := branch (takeCase (fun _ => quick 367148799852857 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 71] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 71] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 71] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 71] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [71] := branch (takeCase (fun _ => quick 26605602571 (by decide)) (takeCase (fun _ => quick 2428312537373 (by decide)) (takeCase (fun _ => quick 169726759477627 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 71] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 71] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 71] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 71] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 791239822925305 781009352847360 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 71] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 71] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 71] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [71] := branch (takeCase (fun _ => quick 545439362089 (by decide)) (takeCase (fun _ => quick 42393400776719 (by decide)) (takeCase (fun _ => quick 1574156136060409 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 71] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 71] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_2 : certified 880983470138005 870586391808000 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 71] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 653632897199165 645270669209600 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 71] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 71] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 71] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [71] := branch (takeCase (fun _ => quick 14260083327571 (by decide)) (takeCase (fun _ => quick 554546320752533 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 71] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 727768953592265 719128751192880 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 71] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 539957610729745 533051736268800 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 71] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 71] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 71] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [71] := branch (takeCase (fun _ => quick 212855531683009 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 601200439924045 592988853542400 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 71] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 446051939298485 440312636467200 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 71] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 71] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 71] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 368477688985705 363078781685760 [71] := branch (takeCase (fun _ => quick 2155119341154907 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 71] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 71] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 71] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 71] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 71] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 71] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 71] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 71] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [71] := branch (takeCase (fun _ => quick 9722783701 (by decide)) (takeCase (fun _ => quick 1152960655619 (by decide)) (takeCase (fun _ => quick 65061417685861 (by decide)) (takeCase (fun _ => quick 8172528408412403 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [71] := branch (takeCase (fun _ => quick 611744464267 (by decide)) (takeCase (fun _ => quick 39612429480989 (by decide)) (takeCase (fun _ => quick 803104154784763 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [71] := branch (takeCase (fun _ => quick 387808722792523 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 71] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [71] := branch (takeCase (fun _ => quick 103424683763 (by decide)) (takeCase (fun _ => quick 5910236257781 (by decide)) (takeCase (fun _ => quick 2074421215607267 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [71] := branch (takeCase (fun _ => quick 134320049069 (by decide)) (takeCase (fun _ => quick 802436838654139 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 71] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [71] := branch (takeCase (fun _ => quick 4451731309957 (by decide)) (takeCase (fun _ => quick 469206437453267 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [71] := branch (takeCase (fun _ => quick 274270310280667 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 71] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [71] := branch (takeCase (fun _ => quick 25500493909187 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 729678829837295 719101199335440 [71] := branch (takeCase (fun _ => quick 8576719359477725 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 71] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 541374615685735 532989487779840 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 71] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 71] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 71] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [71] := branch (takeCase (fun _ => quick 572497134967 (by decide)) (takeCase (fun _ => quick 44900068965713 (by decide)) (takeCase (fun _ => quick 668113113300391 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 71] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_3 : certified 812440133788595 802730000986368 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 71] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 602778163778635 595601348840640 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 71] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 447222508609955 441454271011968 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 71] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 71] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 71] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [71] := branch (takeCase (fun _ => quick 8415408716173 (by decide)) (takeCase (fun _ => quick 589265460852107 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_3 : certified 671146197477535 662017081589760 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 71] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 497947178773655 492047787265440 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 71] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 369444681025615 364728745574400 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 71] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 71] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 71] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [71] := branch (takeCase (fun _ => quick 899856835007455 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 411347669421715 405742173762528 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 71] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 71] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 71] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 71] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [71] := branch (takeCase (fun _ => quick 2692006024613509 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 71] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 71] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 71] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 71] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 71] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 71] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 71] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [31, 71] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 71] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 71] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [71] := branch (takeCase (fun _ => quick 144707996905 (by decide)) (takeCase (fun _ => quick 17047084732751 (by decide)) (takeCase (fun _ => quick 1108550731248313 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [71] := branch (takeCase (fun _ => quick 10480976366071 (by decide)) (takeCase (fun _ => quick 768180119190737 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_4 : certified 749229688596805 736999521350400 [71] := branch (takeCase (fun _ => quick 6619659349474231 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 71] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [71] := branch (takeCase (fun _ => quick 4826666146559 (by decide)) (takeCase (fun _ => quick 276075352009609 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [71] := branch (takeCase (fun _ => quick 34765384600097 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 555880091539565 547796113213440 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 71] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [71] := branch (takeCase (fun _ => quick 89108597884249 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 412427164690645 406448125171200 [71] := branch (takeCase (fun _ => quick 3127894512757639 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 71] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [71] := branch (takeCase (fun _ => quick 4008613952961551 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 71] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 71] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 71] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [71] := branch (takeCase (fun _ => quick 12870476248723 (by decide)) (takeCase (fun _ => quick 604427142218069 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 459205293010945 452897618374656 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 71] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 340700701266185 336618611779464 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 71] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 71] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 71] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 71] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [71] := branch (takeCase (fun _ => quick 21594173898625 (by decide)) (takeCase (fun _ => quick 8726300664131063 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 71] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 71] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 71] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 71] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [71] := branch (takeCase (fun _ => quick 4085672887860379 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 71] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 71] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 71] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 71] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [31, 71] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 71] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [31, 71] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 71] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [31, 71] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 71] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 71] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [71] := branch (takeCase (fun _ => quick 1741356903757 (by decide)) (takeCase (fun _ => quick 84507402953675 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [71] := branch (takeCase (fun _ => quick 30850132527379 (by decide)) (takeCase (fun _ => quick 718742867873237 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 314193095218015 309064050647040 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 71] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [71] := branch (takeCase (fun _ => quick 81396740278331 (by decide)) (takeCase (fun _ => quick 2592658362057325 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [71] := branch (takeCase (fun _ => quick 3257201474706917 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 71] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [71] := branch (takeCase (fun _ => quick 311952113531773 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 71] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 71] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 71] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [71] := branch (takeCase (fun _ => quick 170839477446943 (by decide)) (takeCase (fun _ => quick 9462744470537321 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 71] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [71] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 71] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 71] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [31, 71] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 71] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [71] := branch (takeCase (fun _ => quick 950387325365317 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 71] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [31, 71] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 71] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [31, 71] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 71] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [31, 71] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 71] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 71] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 71] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 71] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [71] := branch (takeCase (fun _ => quick 32811757720129 (by decide)) (takeCase (fun _ => quick 3477132753282359 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [71] := branch (takeCase (fun _ => quick 24096784441759 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 71] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [71] := branch (takeCase (fun _ => quick 1382626960449383 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 71] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [31, 71] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 71] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [71] := branch (takeCase (fun _ => quick 178196794865371 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 71] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [31, 71] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 71] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 71] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 71] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 71] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 71] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 71] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 71] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 71] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [71] := branch (takeCase (fun _ => quick 327211044575749 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 71] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 71] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 71] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 71] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 71] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 71] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 71] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 71] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 71] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 71] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 718295765030155 705835478261760 [71] := branch (takeCase (fun _ => quick 8392375590194137 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 71] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 71] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 71] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 71] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 71] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 71] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 71] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 71] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 71] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 71] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 71] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 71] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 71] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 71] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 71] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 71] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [31, 71] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 71] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 71] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 31, 71] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 71] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 71] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 71] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 71, 93, 95, 115, 155, 195, 213, 247, 285, 299, 345, 355, 403, 437, 465, 589, 713, 741, 897, 923, 1065, 1209, 1235, 1311, 1349, 1495, 1633, 1767, 2015, 2139, 2185, 2201, 2769, 2945, 3565, 3705, 4047, 4485, 4615, 4899, 5681, 6045, 6555, 6603, 6745, 7657, 8165, 8835, 9269, 10695, 11005, 13547, 13845, 17043, 17537, 20235, 21229, 22971, 24495, 27807, 28405, 28613, 31027, 33015, 38285, 40641, 41819, 46345, 50623, 52611, 63687, 67735, 85215, 85839, 87685, 93081, 106145, 114855, 125457, 139035, 143065, 151869, 155135, 176111, 203205, 209095, 253115, 263055, 318435, 403351, 429195, 465405, 528333, 543647, 627285, 658099, 759345, 880555, 961837, 1210053, 1630941, 1974297, 2016755, 2641665, 2718235, 2885511, 3290495, 4809185, 6050265, 8154705, 9871485, 12503881, 14427555, 37511643, 62519405]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 187558215 31 31 184030905 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 73 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*71^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*71^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 71 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 187558215 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 71))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 73^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 73^8 ≤ m := by
      rw [show 73^8=73^7*73 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 187558215*73^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 73 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 73) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=71) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*71^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (71^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 71)]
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
  have lim : 3*N*73^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 187558215 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*71^(h-1)*m
  have en : 3*N*m = 187558215*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 71) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (37511643*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 187558215*M = 37511643*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (37511643*M) := (show Odd 37511643 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 71 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (71, 1, false)] 73 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*71^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := caseK
