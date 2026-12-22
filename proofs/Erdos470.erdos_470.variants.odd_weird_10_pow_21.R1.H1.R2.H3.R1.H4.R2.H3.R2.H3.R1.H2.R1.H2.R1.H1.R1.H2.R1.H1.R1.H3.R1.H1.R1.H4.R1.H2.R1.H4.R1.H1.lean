import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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

private def limit (N D : ℕ) := max 109 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*109*(3000000*109) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*109+1) ≤ N*u*(3000000*109) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*109+1) ≤ N*u^2*(3000000*109))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 109 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*109^3*(3000000*109)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*109 ≤ q := by omega
  have pp : 109 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*109 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 109^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<109) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 109^3 ≤ p^a*q^(b-1) := by
      have l : 109^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 109^3=109*109^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 109 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*109+1) ≤ N*p^a*(3000000*109) := by
    have t : D*(u+1)*(3000000*109+1) ≤ N*u*(3000000*109) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*109+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*109 ≤ q-3000000*109 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    109 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 109 n)
    (cap : 10^21 ≤ 3*(N*(109+2*n)^a)*(109+2*n) ∨
      D*(109+2*n)^2 ≤ N*(108+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 109+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (108+2*n) (by omega)
      rw [show 108+2*n+1 = 109+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (108+2*n)^2*x) eq
      have pos : 0 < (108+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-54) (by omega)
  rw [show 109+2*(k-54)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*109^2≤N*108^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*109^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*109^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*109^2) :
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
private lemma z_1_1_1_1_11_109 : safe 94219385 92897280 1 109 17 :=
  scan_sound 94219385 92897280 1 109 [(198112897,15),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1839551635,12),(3,0),(533027279,11),(7,0),(3,0),(115,0),(2534594407,10),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 94219385 92897280 1 := block (n:=17) z_1_1_1_1_11_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_109 : safe 94219385 92897280 2 109 17 :=
  scan_sound 94219385 92897280 2 109 [(221534898661,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(48328385005,0),(3,0),(81173882821,0),(7,0),(3,0),(268423957213,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 94219385 92897280 2 := block (n:=17) z_1_1_1_1_12_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_109 : safe 94219385 92897280 3 109 17 :=
  scan_sound 94219385 92897280 3 109 [(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(14417880688531,0),(3,0),(9880284804119,0),(7,0),(3,0),(115,0),(19323969118687,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 94219385 92897280 3 := block (n:=17) z_1_1_1_1_13_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_109 : safe 94219385 92897280 4 109 17 :=
  scan_sound 94219385 92897280 4 109 [(155,0),(3,0),(2730768318674989,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4238136949788397,0),(3,0),(3408450992521693,0),(7,0),(3,0),(2949443018900941,0),(3583564051765885,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 94219385 92897280 4 := block (n:=17) z_1_1_1_1_14_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_109 : safe 94219385 92897280 5 109 8 :=
  scan_sound 94219385 92897280 5 109 [(271389223083997297,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 94219385 92897280 5 := block (n:=8) z_1_1_1_1_15_109 (by decide)
private lemma b_1_1_1_1_16 : barrier 94219385 92897280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 94219385 92897280 [] := by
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

private lemma row_1_1_1_1 : certified 880555 860160 [107] := branch (takeCase row_1_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 184308807637 (by decide)) (takeCase (fun _ => quick 8794999118015 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_109 : safe 2920800935 2882718720 1 109 22 :=
  scan_sound 2920800935 2882718720 1 109 [(56963286367,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(72514424077,0),(3,0),(28225753169,0),(7,0),(3,0),(115,0),(3605864377,0),(3,0),(11,0),(5,0),(3,0),(76031588327,0),(95,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2920800935 2882718720 1 := block (n:=22) z_1_1_1_2_11_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_109 : safe 2920800935 2882718720 2 109 22 :=
  scan_sound 2920800935 2882718720 2 109 [(5282149918075,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7921442175091,0),(3,0),(5949482336155,0),(7,0),(3,0),(9025481243011,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(7576741117507,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2920800935 2882718720 2 := block (n:=22) z_1_1_1_2_12_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_109 : safe 2920800935 2882718720 3 109 22 :=
  scan_sound 2920800935 2882718720 3 109 [(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(990977726028301,0),(3,0),(582996651412745,0),(7,0),(3,0),(115,0),(285761632773697,0),(3,0),(11,0),(5,0),(3,0),(1730459551232927,0),(1235,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2920800935 2882718720 3 := block (n:=22) z_1_1_1_2_13_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_109 : safe 2920800935 2882718720 4 109 22 :=
  scan_sound 2920800935 2882718720 4 109 [(155,0),(3,0),(49754245939260979,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(87012193517160307,0),(3,0),(116593221934449283,0),(7,0),(3,0),(40578251463411859,0),(176335767461764579,0),(3,0),(11,0),(5,0),(3,0),(198703313771777635,0),(25498397248280083,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2920800935 2882718720 4 := block (n:=22) z_1_1_1_2_14_109 (by decide)
private lemma b_1_1_1_2_15 : barrier 2920800935 2882718720 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 2920800935 2882718720 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2920800935 2882718720 [] := by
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

private lemma row_1_1_1_2 : certified 27297205 26691840 [107] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5325815878027 (by decide)) (takeCase (fun _ => quick 679032016123745 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [107] := branch (takeCase (fun _ => quick 532735232563 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [107] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [107] := branch (takeCase (fun _ => quick 191975115997939 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 107] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_109 : safe 2167045855 2140508160 1 109 27 :=
  scan_sound 2167045855 2140508160 1 109 [(17746945319,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(40668283109,0),(3,0),(48197685001,0),(7,0),(3,0),(115,0),(23803045169,0),(3,0),(11,0),(5,0),(3,0),(35048574319,0),(95,0),(3,0),(5,0),(26631174551,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 2167045855 2140508160 1 := block (n:=27) z_1_1_2_1_11_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_109 : safe 2167045855 2140508160 2 109 27 :=
  scan_sound 2167045855 2140508160 2 109 [(3958437635939,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4751668546715,0),(3,0),(979054003331,0),(7,0),(3,0),(7411497554219,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(2714607742955,0),(3,0),(5,0),(9653992311491,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 2167045855 2140508160 2 := block (n:=27) z_1_1_2_1_12_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_109 : safe 2167045855 2140508160 3 109 27 :=
  scan_sound 2167045855 2140508160 3 109 [(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(546490850829797,0),(3,0),(224221213289473,0),(7,0),(3,0),(115,0),(354291454083449,0),(3,0),(11,0),(5,0),(3,0),(274869262684519,0),(1235,0),(3,0),(5,0),(471523284396767,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 2167045855 2140508160 3 := block (n:=27) z_1_1_2_1_13_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_109 : safe 2167045855 2140508160 4 109 27 :=
  scan_sound 2167045855 2140508160 4 109 [(155,0),(3,0),(34048964049719387,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(82217791104563099,0),(3,0),(59031318661186091,0),(7,0),(3,0),(64519534010246075,0),(133016159343854219,0),(3,0),(11,0),(5,0),(3,0),(10221316442865419,0),(8270497298917691,0),(3,0),(5,0),(155,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 2167045855 2140508160 4 := block (n:=27) z_1_1_2_1_14_109 (by decide)
private lemma b_1_1_2_1_15 : barrier 2167045855 2140508160 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_16 : barrier 2167045855 2140508160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 2167045855 2140508160 [] := by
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

private lemma row_1_1_2_1 : certified 20252765 19819520 [107] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3562456895219 (by decide)) (takeCase (fun _ => quick 183019433001369 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 627835715 615024480 [107] := branch (takeCase (fun _ => quick 7944468485 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 134962832280749 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [107] := branch (takeCase (fun _ => quick 5596053988421 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [107] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 107] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_1_3_1 : certified 465813595 455884800 [107] := branch (takeCase (fun _ => quick 411707677 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 26333213349253 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [107] := branch (takeCase (fun _ => quick 211249708867 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 537545831974363 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [107] := branch (takeCase (fun _ => quick 124099617700867 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 107] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [107] := branch (takeCase (fun _ => quick 38665121003 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 46378038435011 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [107] := branch (takeCase (fun _ => quick 2555817132341 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 107] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 107] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [107] := branch (takeCase (fun _ => quick 86872702194491 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [107] := branch (takeCase (fun _ => quick 141936812743013 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 107] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [107] := branch (takeCase (fun _ => quick 1125026373527677 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 107] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 107] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 107] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_109 : safe 1790168315 1769693184 1 109 33 :=
  scan_sound 1790168315 1769693184 1 109 [(14617790875,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(34750123733,0),(7,0),(3,0),(23,0),(48842866141,1),(3,0),(11,0),(5,0),(3,0),(10669797443,0),(19,0),(3,0),(5,0),(185652624715,0),(3,0),(7,0),(113654991349,0),(3,0),(295828564457,0),(13,0),(3,0),(37545603035,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1790168315 1769693184 1 := block (n:=33) z_1_2_1_1_11_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_109 : safe 1790168315 1769693184 2 109 33 :=
  scan_sound 1790168315 1769693184 2 109 [(5944809520423,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(13329540293575,0),(7,0),(3,0),(18946366375759,0),(13,0),(3,0),(11,0),(5,0),(3,0),(31,0),(37193893302031,0),(3,0),(5,0),(16639071325447,0),(3,0),(7,0),(19,0),(3,0),(21257026413295,0),(13,0),(3,0),(47788786719655,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1790168315 1769693184 2 := block (n:=33) z_1_2_1_1_12_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_109 : safe 1790168315 1769693184 3 109 33 :=
  scan_sound 1790168315 1769693184 3 109 [(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(2197486495605869,0),(7,0),(3,0),(115,0),(320822461728901,0),(3,0),(11,0),(5,0),(3,0),(866681133154523,0),(247,0),(3,0),(5,0),(686157008951539,0),(3,0),(7,0),(242259676036813,0),(3,0),(1558052446858361,0),(13,0),(3,0),(1743517641839651,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1790168315 1769693184 3 := block (n:=33) z_1_2_1_1_13_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_109 : safe 1790168315 1769693184 4 109 33 :=
  scan_sound 1790168315 1769693184 4 109 [(31,0),(3,0),(126661723664723647,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(65633265280595023,0),(7,0),(3,0),(530995407006989983,0),(458506267262184751,0),(3,0),(11,0),(5,0),(3,0),(15001510028406703,0),(143642730002572831,0),(3,0),(5,0),(31,0),(3,0),(7,0),(31,0),(3,0),(191782616414268895,0),(13,0),(3,0),(472730357704086031,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1790168315 1769693184 4 := block (n:=33) z_1_2_1_1_14_109 (by decide)
private lemma b_1_2_1_1_15 : barrier 1790168315 1769693184 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_1_16 : barrier 1790168315 1769693184 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1790168315 1769693184 [] := by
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

private lemma row_1_2_1_1 : certified 16730545 16386048 [107] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 750353364343 (by decide)) (takeCase (fun _ => quick 1905334836679205 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [107] := branch (takeCase (fun _ => quick 17572280353 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 57226290303913 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [107] := branch (takeCase (fun _ => quick 232172371297 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [107] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 107] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_109 : safe 41173871245 40776680448 1 109 48 :=
  scan_sound 41173871245 40776680448 1 109 [(151501900061,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(3351463129075,0),(7,0),(3,0),(23,0),(1125019575851,0),(3,0),(11,0),(5,0),(3,0),(1096038635701,0),(19,0),(3,0),(5,0),(6370247088365,0),(3,0),(7,0),(4672802243027,0),(3,0),(2201203148287,0),(13,0),(3,0),(6841284979933,0),(5,0),(3,0),(875440974787,0),(13,0),(3,0),(5,0),(11,0),(3,0),(2493350798311,0),(806444252825,0),(3,0),(7092033267589,0),(1494799172831,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_205 : safe 41173871245 40776680448 1 205 1 :=
  scan_sound 41173871245 40776680448 1 205 [(5,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 41173871245 40776680448 1 := block (n:=49) (join z_1_2_2_1_11_109 z_1_2_2_1_11_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_109 : safe 41173871245 40776680448 2 109 48 :=
  scan_sound 41173871245 40776680448 2 109 [(260861785887089,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(45542008511441,0),(7,0),(3,0),(416704625230217,0),(13,0),(3,0),(11,0),(5,0),(3,0),(31,0),(623202592026569,0),(3,0),(5,0),(717212779095185,0),(3,0),(7,0),(19,0),(3,0),(1143106596371177,0),(13,0),(3,0),(924319610944241,0),(5,0),(3,0),(886212232199345,0),(951805116544097,0),(3,0),(5,0),(11,0),(3,0),(403,0),(898843277914073,0),(3,0),(19,0),(430296567565097,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_205 : safe 41173871245 40776680448 2 205 1 :=
  scan_sound 41173871245 40776680448 2 205 [(5,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 41173871245 40776680448 2 := block (n:=49) (join z_1_2_2_1_12_109 z_1_2_2_1_12_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_109 : safe 41173871245 40776680448 3 109 48 :=
  scan_sound 41173871245 40776680448 3 109 [(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(68779311801667099,0),(7,0),(3,0),(115,0),(3840209155514819,0),(3,0),(11,0),(5,0),(3,0),(7304331115908061,0),(247,0),(3,0),(5,0),(29132843712551813,0),(3,0),(7,0),(11233976676786875,0),(3,0),(5054918389154287,0),(13,0),(3,0),(24629080070764501,0),(5,0),(3,0),(7566901325005579,0),(13,0),(3,0),(5,0),(11,0),(3,0),(167155633225698919,0),(11860479383372057,0),(3,0),(14413386012517069,0),(17762565129673871,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_205 : safe 41173871245 40776680448 3 205 1 :=
  scan_sound 41173871245 40776680448 3 205 [(5,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 41173871245 40776680448 3 := block (n:=49) (join z_1_2_2_1_13_109 z_1_2_2_1_13_205) (by decide)
private lemma b_1_2_2_1_14 : barrier 41173871245 40776680448 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_15 : barrier 41173871245 40776680448 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 41173871245 40776680448 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 41173871245 40776680448 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_2_2_1_11
  · exact b_1_2_2_1_12
  · exact b_1_2_2_1_13
  · exact b_1_2_2_1_14
  · exact b_1_2_2_1_15
  · exact b_1_2_2_1_16

private lemma row_1_2_2_1 : certified 384802535 377561856 [107] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 76371224920481 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [107] := branch (takeCase (fun _ => quick 12304287239 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 1134302564784191 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [107] := branch (takeCase (fun _ => quick 91947146935367 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 107] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [107] := branch (takeCase (fun _ => quick 49024006159 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1620527097050887 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [107] := branch (takeCase (fun _ => quick 3829916582929 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 107] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [107] := branch (takeCase (fun _ => quick 1462263005897 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [107] := branch (takeCase (fun _ => quick 115913089218071 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 107] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 107] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [107] := branch (takeCase (fun _ => quick 8796436532777273 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 107] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 107] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 107] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_109 : safe 34013197985 33628815360 1 109 34 :=
  scan_sound 34013197985 33628815360 1 109 [(29145076057,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(778193824411,0),(3,0),(104446222967,0),(7,0),(3,0),(115,0),(685269854287,0),(3,0),(11,0),(5,0),(3,0),(344518636817,0),(95,0),(3,0),(5,0),(3784205545,0),(3,0),(7,0),(108698853079,0),(3,0),(1099252876691,0),(13,0),(3,0),(414288927257,0),(5,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 34013197985 33628815360 1 := block (n:=34) z_1_3_1_1_11_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_109 : safe 34013197985 33628815360 2 109 34 :=
  scan_sound 34013197985 33628815360 2 109 [(43521692956957,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(103917419333605,0),(3,0),(78860677368829,0),(7,0),(3,0),(113888046422869,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(124490225110165,0),(3,0),(5,0),(59579917821373,0),(3,0),(7,0),(95,0),(3,0),(136810335020341,0),(13,0),(3,0),(88588119945373,0),(5,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 34013197985 33628815360 2 := block (n:=34) z_1_3_1_1_12_109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_109 : safe 34013197985 33628815360 3 109 34 :=
  scan_sound 34013197985 33628815360 3 109 [(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10592788300580251,0),(3,0),(12354316688677247,0),(7,0),(3,0),(115,0),(12388249540024327,0),(3,0),(11,0),(5,0),(3,0),(13921119946024217,0),(1235,0),(3,0),(5,0),(6746681928523681,0),(3,0),(7,0),(149529636348319,0),(3,0),(6189098900220611,0),(13,0),(3,0),(14849975899995569,0),(5,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 34013197985 33628815360 3 := block (n:=34) z_1_3_1_1_13_109 (by decide)
private lemma b_1_3_1_1_14 : barrier 34013197985 33628815360 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_15 : barrier 34013197985 33628815360 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 34013197985 33628815360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 34013197985 33628815360 [] := by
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

private lemma row_1_3_1_1 : certified 317880355 311377920 [107] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 61622289746317 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [107] := branch (takeCase (fun _ => quick 19639770235 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1201309682589907 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [107] := branch (takeCase (fun _ => quick 55215797667643 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 107] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [107] := branch (takeCase (fun _ => quick 31606699619 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1564921687197179 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [107] := branch (takeCase (fun _ => quick 4269176442941 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [107] := branch (takeCase (fun _ => quick 3973585816517501 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 107] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [107] := branch (takeCase (fun _ => quick 1881590513557 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [107] := branch (takeCase (fun _ => quick 10887615613387 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 107] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [107] := branch (takeCase (fun _ => quick 74298264386867 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [107] := branch (takeCase (fun _ => quick 2411187840886637 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 107] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 107] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 107] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 107] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (capEnd (by decide)))))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [107] := branch (takeCase (fun _ => quick 52157685799 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 987752367932383 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [107] := branch (takeCase (fun _ => quick 3435406135801 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [107] := branch (takeCase (fun _ => quick 786563607567673 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 107] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [107] := branch (takeCase (fun _ => quick 11990722942577 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [107] := branch (takeCase (fun _ => quick 299393504927375 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 107] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [107] := branch (takeCase (fun _ => quick 66376234174135 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [107] := branch (takeCase (fun _ => quick 1307083680956521 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 107] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [107] := branch (takeCase (fun _ => quick 5919648687857249 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 107] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 107] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 107] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (capEnd (by decide))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [107] := branch (takeCase (fun _ => quick 8069622301 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [107] := branch (takeCase (fun _ => quick 75021643227715 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 107] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [107] := branch (takeCase (fun _ => quick 53135260464107 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [107] := branch (takeCase (fun _ => quick 1047028354497077 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 107] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [107] := branch (takeCase (fun _ => quick 172412316834637 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 107] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 107] := branch (capEnd (by decide))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 107] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 107] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [107] := branch (takeCase (fun _ => quick 50408878994191 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [107] := branch (takeCase (fun _ => quick 4616257509760273 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 107] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [107] := branch (takeCase (fun _ => quick 4306207427254217 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 107] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 107] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 107] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [107] := branch (takeCase (fun _ => quick 84234462697621 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 107] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 107] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 107] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 107] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 107] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 107] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 107] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 107] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 107] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 107] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_109 : safe 1224852005 1214300160 1 109 48 :=
  scan_sound 1224852005 1214300160 1 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(17559641887,0),(3,0),(31869447755,1),(7,0),(3,0),(115,0),(9327486019,0),(3,0),(11,0),(5,0),(3,0),(21056373149,0),(95,0),(3,0),(5,0),(26276141461,0),(3,0),(7,0),(10260539179,0),(3,0),(30688419767,0),(13,0),(3,0),(28310110469,0),(5,0),(3,0),(22493113499,0),(65,0),(3,0),(5,0),(11,0),(3,0),(23719605983,0),(41928652705,0),(3,0),(4105876205,0),(6246690199,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_205 : safe 1224852005 1214300160 1 205 14 :=
  scan_sound 1224852005 1214300160 1 205 [(5,0),(3,0),(11,0),(15030331771,0),(3,0),(5,0),(7,0),(3,0),(13,0),(38960576191,0),(3,0),(95,0),(115,0),(3,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1224852005 1214300160 1 := block (n:=62) (join z_2_1_1_1_11_109 z_2_1_1_1_11_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_109 : safe 1224852005 1214300160 2 109 48 :=
  scan_sound 1224852005 1214300160 2 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2454938784097,0),(3,0),(1898704248985,0),(7,0),(3,0),(1263645045265,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(1354619347537,0),(3,0),(5,0),(5021597073241,0),(3,0),(7,0),(95,0),(3,0),(2622192286321,0),(13,0),(3,0),(258723943609,0),(5,0),(3,0),(2146126448761,0),(3778790890921,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(2988906909409,0),(3,0),(95,0),(8976280960177,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_205 : safe 1224852005 1214300160 2 205 14 :=
  scan_sound 1224852005 1214300160 2 205 [(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(10113181181473,0),(3,0),(8101926602329,0),(3760622693065,0),(3,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1224852005 1214300160 2 := block (n:=62) (join z_2_1_1_1_12_109 z_2_1_1_1_12_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_109 : safe 1224852005 1214300160 3 109 48 :=
  scan_sound 1224852005 1214300160 3 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(258036010139167,0),(3,0),(77538856966067,0),(7,0),(3,0),(115,0),(284814187856539,0),(3,0),(11,0),(5,0),(3,0),(17795454111749,0),(1235,0),(3,0),(5,0),(61748974405357,0),(3,0),(7,0),(1049612729596243,0),(3,0),(240654304671527,0),(13,0),(3,0),(674187429972413,0),(5,0),(3,0),(849019523764259,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1314781493925215,0),(1128628140520993,0),(3,0),(452905869048437,0),(819831906700999,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_205 : safe 1224852005 1214300160 3 205 14 :=
  scan_sound 1224852005 1214300160 3 205 [(5,0),(3,0),(11,0),(1481093905385923,0),(3,0),(5,0),(7,0),(3,0),(13,0),(61281792145663,0),(3,0),(95,0),(1495,0),(3,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1224852005 1214300160 3 := block (n:=62) (join z_2_1_1_1_13_109 z_2_1_1_1_13_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_109 : safe 1224852005 1214300160 4 109 43 :=
  scan_sound 1224852005 1214300160 4 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(20294650788180577,0),(3,0),(60761829413537041,0),(7,0),(3,0),(23955191634914497,0),(37470293477849137,0),(3,0),(11,0),(5,0),(3,0),(27700072399930801,0),(124334417125258561,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(21248132054148481,0),(13,0),(3,0),(163766318047379281,0),(5,0),(3,0),(233018729265777361,0),(110882995919116081,0),(3,0),(5,0),(11,0),(3,0),(183405391834116961,0),(241430049013394785,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1224852005 1214300160 4 := block (n:=43) z_2_1_1_1_14_109 (by decide)
private lemma b_2_1_1_1_15 : barrier 1224852005 1214300160 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_16 : barrier 1224852005 1214300160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1224852005 1214300160 [] := by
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

private lemma row_2_1_1_1 : certified 11447215 11243520 [107] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 680434851049 (by decide)) (takeCase (fun _ => quick 1426954460411 (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_109 : safe 37970412155 37681251840 1 109 48 :=
  scan_sound 37970412155 37681251840 1 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(771572005973,0),(7,0),(3,0),(115,0),(815865024349,0),(3,0),(11,0),(5,0),(3,0),(891096656579,0),(95,0),(3,0),(5,0),(193828801483,0),(3,0),(7,0),(770452877173,0),(3,0),(958320692585,0),(13,0),(3,0),(68303950427,0),(5,0),(3,0),(311047824389,0),(65,0),(3,0),(5,0),(11,0),(3,0),(159877640513,0),(89027946559,0),(3,0),(109102177139,0),(888746062729,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_205 : safe 37970412155 37681251840 1 205 29 :=
  scan_sound 37970412155 37681251840 1 205 [(5,0),(3,0),(11,0),(167296396069,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1134018655585,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(335125572209,0),(1747846144879,0),(3,0),(5,0),(13,0),(3,0),(443406726221,0),(11,0),(3,0),(888748712063,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 37970412155 37681251840 1 := block (n:=77) (join z_2_1_1_2_11_109 z_2_1_1_2_11_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_109 : safe 37970412155 37681251840 2 109 48 :=
  scan_sound 37970412155 37681251840 2 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(71129641302991,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(55770502580623,0),(3,0),(5,0),(42935636937607,0),(3,0),(7,0),(95,0),(3,0),(148507236057967,0),(13,0),(3,0),(2713052893735,0),(5,0),(3,0),(237246730560103,0),(2734975435063,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(67215302118655,0),(3,0),(95,0),(235851345585967,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_205 : safe 37970412155 37681251840 2 205 29 :=
  scan_sound 37970412155 37681251840 2 205 [(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(77383823195071,0),(3,0),(91619805228679,0),(359990490091543,0),(3,0),(331360950848143,0),(5,0),(3,0),(95,0),(258929362056799,0),(3,0),(5,0),(13,0),(3,0),(433408252510039,0),(11,0),(3,0),(149067968587135,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 37970412155 37681251840 2 := block (n:=77) (join z_2_1_1_2_12_109 z_2_1_1_2_12_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_109 : safe 37970412155 37681251840 3 109 48 :=
  scan_sound 37970412155 37681251840 3 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(1624424685161989,0),(3,0),(11,0),(5,0),(3,0),(6505191574866779,0),(1235,0),(3,0),(5,0),(19470451302258547,0),(3,0),(7,0),(29112476686217293,0),(3,0),(13535541126211577,0),(13,0),(3,0),(28939367515579043,0),(5,0),(3,0),(5058364580761469,0),(65,0),(3,0),(5,0),(11,0),(3,0),(34924024008557249,0),(9045079420051903,0),(3,0),(39410473504963307,0),(14239763951959129,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_205 : safe 37970412155 37681251840 3 205 29 :=
  scan_sound 37970412155 37681251840 3 205 [(5,0),(3,0),(11,0),(46778283248263645,0),(3,0),(5,0),(7,0),(3,0),(13,0),(41302110216497953,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(105627882706381903,0),(3,0),(5,0),(13,0),(3,0),(17757560538039893,0),(11,0),(3,0),(59625256928811647,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 37970412155 37681251840 3 := block (n:=77) (join z_2_1_1_2_13_109 z_2_1_1_2_13_205) (by decide)
private lemma b_2_1_1_2_14 : barrier 37970412155 37681251840 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_15 : barrier 37970412155 37681251840 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 37970412155 37681251840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 37970412155 37681251840 [] := by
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

private lemma row_2_1_1_2 : certified 354863665 348900480 [107] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 79699331711479 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [107] := branch (takeCase (fun _ => quick 4768901410111 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [107] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 107] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_109 : safe 28171596115 27979499520 1 109 48 :=
  scan_sound 28171596115 27979499520 1 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(616974841963,0),(95,0),(3,0),(5,0),(552460231475,0),(3,0),(7,0),(725955258893,0),(3,0),(897688420705,0),(13,0),(3,0),(654233984323,0),(5,0),(3,0),(630803777053,0),(65,0),(3,0),(5,0),(11,0),(3,0),(964193055865,0),(241579512071,0),(3,0),(222926042011,0),(1110124342913,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_205 : safe 28171596115 27979499520 1 205 44 :=
  scan_sound 28171596115 27979499520 1 205 [(5,0),(3,0),(11,0),(1009860115517,0),(3,0),(5,0),(7,0),(3,0),(13,0),(524708855705,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1181881352233,0),(9565637303,0),(3,0),(5,0),(13,0),(3,0),(329466201637,0),(11,0),(3,0),(489912667975,0),(7,0),(3,0),(30766080193,0),(5,0),(3,0),(616338773923,0),(621743003465,0),(3,0),(5,0),(956756777195,0),(3,0),(416166989407,0),(128250228293,0),(3,0),(7,0),(17,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 28171596115 27979499520 1 := block (n:=92) (join z_2_1_2_1_11_109 z_2_1_2_1_11_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_109 : safe 28171596115 27979499520 2 109 48 :=
  scan_sound 28171596115 27979499520 2 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(155,0),(89238659035607,0),(3,0),(5,0),(43864146659855,0),(3,0),(7,0),(95,0),(3,0),(16111916689079,0),(13,0),(3,0),(87846989235119,0),(5,0),(3,0),(91415581390319,0),(94170617157695,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(65381745578951,0),(3,0),(95,0),(169126271417975,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_205 : safe 28171596115 27979499520 2 205 44 :=
  scan_sound 28171596115 27979499520 2 205 [(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(242302234144391,0),(3,0),(122815812940559,0),(214169251139615,0),(3,0),(48629575431383,0),(5,0),(3,0),(95,0),(285816803675687,0),(3,0),(5,0),(13,0),(3,0),(265829610486623,0),(11,0),(3,0),(167967153131591,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(372721089387047,0),(3,0),(5,0),(95,0),(3,0),(270512221110839,0),(254225487993887,0),(3,0),(7,0),(17,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 28171596115 27979499520 2 := block (n:=92) (join z_2_1_2_1_12_109 z_2_1_2_1_12_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_109 : safe 28171596115 27979499520 3 109 48 :=
  scan_sound 28171596115 27979499520 3 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(5089453359146563,0),(1235,0),(3,0),(5,0),(5707016498728859,0),(3,0),(7,0),(16508061326539301,0),(3,0),(22127860129078129,0),(13,0),(3,0),(1830236893394251,0),(5,0),(3,0),(30867754734488533,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1388478675376633,0),(28145416121632391,0),(3,0),(21244662999762259,0),(17532270785455313,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_205 : safe 28171596115 27979499520 3 205 44 :=
  scan_sound 28171596115 27979499520 3 205 [(5,0),(3,0),(11,0),(3191356444312373,0),(3,0),(5,0),(7,0),(3,0),(13,0),(24051801942488921,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(7501333939579031,0),(3,0),(5,0),(13,0),(3,0),(69080469760997869,0),(11,0),(3,0),(78570728669458759,0),(7,0),(3,0),(79096273262282641,0),(5,0),(3,0),(57384082379492203,0),(28183627646750057,0),(3,0),(5,0),(48652915867898819,0),(3,0),(65,0),(63921152697064781,0),(3,0),(7,0),(17,0),(3,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 28171596115 27979499520 3 := block (n:=92) (join z_2_1_2_1_13_109 z_2_1_2_1_13_205) (by decide)
private lemma b_2_1_2_1_14 : barrier 28171596115 27979499520 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_15 : barrier 28171596115 27979499520 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 28171596115 27979499520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 28171596115 27979499520 [] := by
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

private lemma row_2_1_2_1 : certified 263285945 259069440 [107] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1943866731263 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [107] := branch (takeCase (fun _ => quick 79515374489 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1940145689267873 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [107] := branch (takeCase (fun _ => quick 165487730322137 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [107] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 107] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [107] := branch (takeCase (fun _ => quick 110622308689 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 760296515163481 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [107] := branch (takeCase (fun _ => quick 1839585407119 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [107] := branch (takeCase (fun _ => quick 964750719866959 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 107] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [107] := branch (takeCase (fun _ => quick 2835272944343 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [107] := branch (takeCase (fun _ => quick 82641529776137 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 107] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [107] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [107] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 107] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [107] := branch (takeCase (fun _ => quick 1420706618517095 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 107] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 107] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 107] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_109 : safe 23272188095 23132418048 1 109 48 :=
  scan_sound 23272188095 23132418048 1 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(1875216416333,0),(13,0),(3,0),(4007626009991,0),(5,0),(3,0),(808182170201,0),(13,0),(3,0),(5,0),(11,0),(3,0),(2761569959813,0),(3771394467835,0),(3,0),(2408326701311,0),(915271988461,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_205 : safe 23272188095 23132418048 1 205 48 :=
  scan_sound 23272188095 23132418048 1 205 [(5,0),(3,0),(11,0),(3629899656697,0),(3,0),(5,0),(7,0),(3,0),(13,0),(347065187365,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(724921661813,0),(2885098289131,0),(3,0),(5,0),(13,0),(3,0),(798645421505,0),(11,0),(3,0),(5085870098747,0),(7,0),(3,0),(2001328921133,0),(5,0),(3,0),(468131412071,0),(4183447507477,0),(3,0),(5,0),(1383081493519,0),(3,0),(5542046668403,0),(3987747748705,0),(3,0),(7,0),(17,0),(3,0),(1208077566431,0),(5,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_301 : safe 23272188095 23132418048 1 301 16 :=
  scan_sound 23272188095 23132418048 1 301 [(7,0),(3,0),(5,0),(5328274514137,0),(3,0),(13,0),(5932080297235,0),(3,0),(49166295767,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(3255434330833,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 23272188095 23132418048 1 := block (n:=112) (join z_2_2_1_1_11_109 (join z_2_2_1_1_11_205 z_2_2_1_1_11_301)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_109 : safe 23272188095 23132418048 2 109 48 :=
  scan_sound 23272188095 23132418048 2 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(455326059209707,0),(13,0),(3,0),(207987080268163,0),(5,0),(3,0),(631997296127683,0),(599291804158675,0),(3,0),(5,0),(11,0),(3,0),(5239,0),(347381923167163,0),(3,0),(19,0),(323522741358763,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_205 : safe 23272188095 23132418048 2 205 48 :=
  scan_sound 23272188095 23132418048 2 205 [(5,0),(3,0),(11,0),(403,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1081680166903675,0),(3,0),(673071115244899,0),(132659147861299,0),(3,0),(9066723647371,0),(5,0),(3,0),(19,0),(334402592462491,0),(3,0),(5,0),(13,0),(3,0),(312159035232115,0),(11,0),(3,0),(1002667806883387,0),(7,0),(3,0),(13,0),(5,0),(3,0),(13,0),(392418497495707,0),(3,0),(5,0),(19,0),(3,0),(1166474783918443,0),(813495733696819,0),(3,0),(7,0),(17,0),(3,0),(1364775970693555,0),(5,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_301 : safe 23272188095 23132418048 2 301 16 :=
  scan_sound 23272188095 23132418048 2 301 [(7,0),(3,0),(5,0),(810800696786371,0),(3,0),(19,0),(499159996109995,0),(3,0),(1337736652983715,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1043274551035603,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 23272188095 23132418048 2 := block (n:=112) (join z_2_2_1_1_12_109 (join z_2_2_1_1_12_205 z_2_2_1_1_12_301)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_109 : safe 23272188095 23132418048 3 109 48 :=
  scan_sound 23272188095 23132418048 3 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(18015845829891869,0),(13,0),(3,0),(21007389238388975,0),(5,0),(3,0),(8401025055379889,0),(13,0),(3,0),(5,0),(11,0),(3,0),(54908057722894085,0),(9153217728020347,0),(3,0),(20861754736704599,0),(34930246241522941,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_205 : safe 23272188095 23132418048 3 205 48 :=
  scan_sound 23272188095 23132418048 3 205 [(5,0),(3,0),(11,0),(140238457551414673,0),(3,0),(5,0),(7,0),(3,0),(13,0),(46584980604106981,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(136918486943039563,0),(3,0),(5,0),(13,0),(3,0),(135913355891634665,0),(11,0),(3,0),(51259603795931963,0),(7,0),(3,0),(63080092830752957,0),(5,0),(3,0),(8967005767308431,0),(254548390438821301,0),(3,0),(5,0),(80798868292870663,0),(3,0),(13,0),(51420342159950281,0),(3,0),(7,0),(17,0),(3,0),(78332083145255927,0),(5,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_301 : safe 23272188095 23132418048 3 301 16 :=
  scan_sound 23272188095 23132418048 3 301 [(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(101063737615288579,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(563935994517214105,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 23272188095 23132418048 3 := block (n:=112) (join z_2_2_1_1_13_109 (join z_2_2_1_1_13_205 z_2_2_1_1_13_301)) (by decide)
private lemma b_2_2_1_1_14 : barrier 23272188095 23132418048 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_15 : barrier 23272188095 23132418048 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 23272188095 23132418048 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 23272188095 23132418048 [] := by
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

private lemma row_2_2_1_1 : certified 217497085 214189056 [107] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 43166667564691 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [107] := branch (takeCase (fun _ => quick 298560805861 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 54152108713741 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [107] := branch (takeCase (fun _ => quick 103133742034597 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [107] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 107] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [107] := branch (takeCase (fun _ => quick 254676961661 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 649263512770277 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [107] := branch (takeCase (fun _ => quick 12230358853427 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [107] := branch (takeCase (fun _ => quick 3115333338955331 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 107] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [107] := branch (takeCase (fun _ => quick 2360982951307 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [107] := branch (takeCase (fun _ => quick 71298917116693 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 107] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [107] := branch (takeCase (fun _ => quick 190710255997613 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [107] := branch (takeCase (fun _ => quick 7405703532036419 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 107] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [107] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 107] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 107] := branch (capEnd (by decide))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 107] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 107] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [107] := branch (takeCase (fun _ => quick 13698752569 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 141411746779009 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [107] := branch (takeCase (fun _ => quick 912031714471 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [107] := branch (takeCase (fun _ => quick 986187707586151 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 107] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [107] := branch (takeCase (fun _ => quick 1144291243055 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [107] := branch (takeCase (fun _ => quick 58274198819441 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 107] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [107] := branch (takeCase (fun _ => quick 29895891997609 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [107] := branch (takeCase (fun _ => quick 756913933665079 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 107] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [107] := branch (takeCase (fun _ => quick 288166114947647 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 107] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 107] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 107] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [107] := branch (takeCase (fun _ => quick 1689160622083 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [107] := branch (takeCase (fun _ => quick 77504293856029 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 107] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [107] := branch (takeCase (fun _ => quick 107862881337077 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [107] := branch (takeCase (fun _ => quick 4285367273771243 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 107] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [107] := branch (takeCase (fun _ => quick 75439749369043 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 107] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 107] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 107] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [107] := branch (takeCase (fun _ => quick 21852792176209 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [107] := branch (takeCase (fun _ => quick 445832255310223 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 107] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [107] := branch (takeCase (fun _ => quick 360356321469911 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 107] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 107] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 107] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [107] := branch (takeCase (fun _ => quick 1598232344116363 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 107] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 107] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 107] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 107] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 107] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 107] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 107] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 107] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 107] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 107] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_109 : safe 15923076065 15792537600 1 109 48 :=
  scan_sound 15923076065 15792537600 1 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(247439107291,0),(3,0),(292734466487,0),(7,0),(3,0),(115,0),(295973638543,0),(3,0),(11,0),(5,0),(3,0),(67096990673,0),(95,0),(3,0),(5,0),(1795429801,0),(3,0),(7,0),(513058766359,0),(3,0),(18104592851,0),(13,0),(3,0),(328799637209,0),(5,0),(3,0),(266536488263,0),(65,0),(3,0),(5,0),(11,0),(3,0),(480973646747,0),(455500078309,0),(3,0),(576664036961,0),(202608662323,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_205 : safe 15923076065 15792537600 1 205 20 :=
  scan_sound 15923076065 15792537600 1 205 [(5,0),(3,0),(11,0),(112287868327,0),(3,0),(5,0),(7,0),(3,0),(13,0),(495804175099,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(447810889643,0),(320008520437,0),(3,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 15923076065 15792537600 1 := block (n:=68) (join z_3_1_1_1_11_109 z_3_1_1_1_11_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_109 : safe 15923076065 15792537600 2 109 48 :=
  scan_sound 15923076065 15792537600 2 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2477422390693,0),(3,0),(13011958313917,0),(7,0),(3,0),(6096015308053,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(32069525263957,0),(3,0),(5,0),(75892931894653,0),(3,0),(7,0),(95,0),(3,0),(10401111500533,0),(13,0),(3,0),(9423472906333,0),(5,0),(3,0),(74798811423517,0),(98288018936077,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(27234930114853,0),(3,0),(95,0),(73383083631157,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_205 : safe 15923076065 15792537600 2 205 20 :=
  scan_sound 15923076065 15792537600 2 205 [(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(75551145420133,0),(3,0),(53564990947453,0),(154735784651437,0),(3,0),(39209687117653,0),(5,0),(3,0),(95,0),(65329236894277,0),(3,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 15923076065 15792537600 2 := block (n:=68) (join z_3_1_1_1_12_109 z_3_1_1_1_12_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_109 : safe 15923076065 15792537600 3 109 48 :=
  scan_sound 15923076065 15792537600 3 109 [(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6077971241517019,0),(3,0),(3313929758394047,0),(7,0),(3,0),(115,0),(8362127167699783,0),(3,0),(11,0),(5,0),(3,0),(6590393720986073,0),(1235,0),(3,0),(5,0),(2241989694638689,0),(3,0),(7,0),(6587311886919391,0),(3,0),(14427930451448579,0),(13,0),(3,0),(8054636047930481,0),(5,0),(3,0),(5932511051388143,0),(65,0),(3,0),(5,0),(11,0),(3,0),(12272144965329947,0),(4921075062191461,0),(3,0),(2721612156592649,0),(22478590586847523,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_205 : safe 15923076065 15792537600 3 205 20 :=
  scan_sound 15923076065 15792537600 3 205 [(5,0),(3,0),(11,0),(18674703190650127,0),(3,0),(5,0),(7,0),(3,0),(13,0),(4852499715395131,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0),(28685714632160917,0),(3,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 15923076065 15792537600 3 := block (n:=68) (join z_3_1_1_1_13_109 z_3_1_1_1_13_205) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_109 : safe 15923076065 15792537600 4 109 4 :=
  scan_sound 15923076065 15792537600 4 109 [(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 15923076065 15792537600 4 := block (n:=4) z_3_1_1_1_14_109 (by decide)
private lemma b_3_1_1_1_15 : barrier 15923076065 15792537600 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 15923076065 15792537600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 15923076065 15792537600 [] := by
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

private lemma row_3_1_1_1 : certified 148813795 146227200 [107] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 23415762058573 (by decide)) (takeCase (fun _ => quick 1172259661940519 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [107] := branch (takeCase (fun _ => quick 47383518907 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 838490722424083 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [107] := branch (takeCase (fun _ => quick 17156592980347 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [107] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 107] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [107] := branch (takeCase (fun _ => quick 47062283939 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 510471606945851 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [107] := branch (takeCase (fun _ => quick 1267343889149 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [107] := branch (takeCase (fun _ => quick 2109511252131389 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 107] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [107] := branch (takeCase (fun _ => quick 1414373968213 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [107] := branch (takeCase (fun _ => quick 17948408563723 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 107] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [107] := branch (takeCase (fun _ => quick 25977580861811 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [107] := branch (takeCase (fun _ => quick 578605937624621 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 107] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [107] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 107] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 107] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 107] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [107] := branch (takeCase (fun _ => quick 35648822119 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 526194644449567 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [107] := branch (takeCase (fun _ => quick 66717808057 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [107] := branch (takeCase (fun _ => quick 528384394380793 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 107] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [107] := branch (takeCase (fun _ => quick 29672681777 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [107] := branch (takeCase (fun _ => quick 31761140800367 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 107] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [107] := branch (takeCase (fun _ => quick 5973119766007 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [107] := branch (takeCase (fun _ => quick 910693509215017 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 107] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [107] := branch (takeCase (fun _ => quick 115658392603937 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 107] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 107] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 107] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [107] := branch (takeCase (fun _ => quick 589890611677 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [107] := branch (takeCase (fun _ => quick 10998701344387 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 107] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [107] := branch (takeCase (fun _ => quick 26132817742379 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [107] := branch (takeCase (fun _ => quick 4720438341749 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 107] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [107] := branch (takeCase (fun _ => quick 573878311345933 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 107] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 107] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 107] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [107] := branch (takeCase (fun _ => quick 19410842766415 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [107] := branch (takeCase (fun _ => quick 128957631739345 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 107] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [107] := branch (takeCase (fun _ => quick 467445692645513 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 107] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 107] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 107] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [107] := branch (takeCase (fun _ => quick 210677392876117 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 107] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 107] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 107] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 107] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 107] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 107] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 107] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 107] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 107] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 107] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [107] := branch (takeCase (fun _ => quick 15022124281 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 305895048045121 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [107] := branch (takeCase (fun _ => quick 207449931751 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [107] := branch (takeCase (fun _ => quick 680773547271079 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 107] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [107] := branch (takeCase (fun _ => quick 504851916143 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [107] := branch (takeCase (fun _ => quick 15546446053745 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 107] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [107] := branch (takeCase (fun _ => quick 16242154280041 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [107] := branch (takeCase (fun _ => quick 299806594560631 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 107] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [107] := branch (takeCase (fun _ => quick 26276899229567 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 107] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 107] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 107] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [107] := branch (takeCase (fun _ => quick 3901133211715 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [107] := branch (takeCase (fun _ => quick 90764340248797 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [107] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 107] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [107] := branch (takeCase (fun _ => quick 14567175055541 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [107] := branch (takeCase (fun _ => quick 757218301510091 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 107] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [107] := branch (takeCase (fun _ => quick 299864545354003 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 107] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 107] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 107] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [107] := branch (takeCase (fun _ => quick 7528933215505 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [107] := branch (takeCase (fun _ => quick 67162712999119 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 107] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [107] := branch (takeCase (fun _ => quick 176249872022807 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 107] := branch (takeCase row_4_3_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 107] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 107] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [107] := branch (takeCase (fun _ => quick 1032617950624459 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 107] := branch (takeCase row_4_4_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 107] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 107] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [107] := branch (takeCase (fun _ => quick 1803001179967849 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 107] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 107] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 107] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 107] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 107] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 107] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 107] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 107] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (capEnd (by decide))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [107] := branch (takeCase (fun _ => quick 258990111133 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [107] := branch (takeCase (fun _ => quick 12321415919299 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [107] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 107] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [107] := branch (takeCase (fun _ => quick 5769986556011 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [107] := branch (takeCase (fun _ => quick 29013756697781 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 107] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [107] := branch (takeCase (fun _ => quick 260960149811917 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 107] := branch (takeCase row_5_1_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 107] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 107] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [107] := branch (takeCase (fun _ => quick 41011363517839 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [107] := branch (takeCase (fun _ => quick 175231486698385 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 107] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [107] := branch (takeCase (fun _ => quick 659637055439177 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 107] := branch (takeCase row_5_2_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [107] := branch (takeCase (fun _ => quick 3465326605999519 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 107] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 107] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 107] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [107] := branch (takeCase (fun _ => quick 137134238006293 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 107] := branch (takeCase row_5_3_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [107] := branch (takeCase (fun _ => quick 1057218536002739 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 107] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 107] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 107] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [107] := branch (takeCase (fun _ => quick 14091705168857143 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 107] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 107] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 107] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 107] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 107] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 107] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 107] := branch (takeCase row_5_6_1 (capEnd (by decide)))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 107] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (capEnd (by decide)))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [107] := branch (takeCase (fun _ => quick 5111634176977 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [107] := branch (takeCase (fun _ => quick 70783933545487 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 107] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [107] := branch (takeCase (fun _ => quick 114283725501527 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [107] := branch (takeCase (fun _ => quick 2300436837347465 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 107] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [107] := branch (takeCase (fun _ => quick 757395492289 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 107] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 107] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 107] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [107] := branch (takeCase (fun _ => quick 611674086934795 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [107] := branch (takeCase (fun _ => quick 10433589979448341 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 107] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [107] := branch (takeCase (fun _ => quick 14316820994905901 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 107] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 107] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 107] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [107] := branch (takeCase (fun _ => quick 2180146252309033 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 107] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 107] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 107] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 107] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 107] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (capEnd (by decide))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 107] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 107] := branch (takeCase row_6_5_1 (capEnd (by decide)))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 107] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 107] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 107] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [107] := branch (takeCase (fun _ => quick 39758738531797 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [107] := branch (takeCase (fun _ => quick 1943323715451787 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 107] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [107] := branch (takeCase (fun _ => quick 1280077134196979 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 107] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 107] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 107] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [107] := branch (takeCase (fun _ => quick 1445980040564599 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 107] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 107] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 107] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (capEnd (by decide)))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 107] := branch (capEnd (by decide))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 107] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 107] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 107] := branch (capEnd (by decide))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 107] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 107] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 107] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 107] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 107] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [107] := branch (takeCase (fun _ => quick 1002623374836457 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 107] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 107] := branch (capEnd (by decide))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 107] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 107] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 107] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 107] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 107] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 107] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 107] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 107] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 107] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 107] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 107] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 107] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 107] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 107] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 107] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 107] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 107] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 107] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 107] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 107] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 107] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 107] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 107] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 107] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 107] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 107] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 107] := branch (takeCase row_12_1 (capEnd (by decide)))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 107] := branch (capEnd (by decide))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 107] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 107] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 93, 95, 107, 115, 155, 195, 247, 285, 299, 321, 345, 403, 437, 465, 535, 589, 713, 741, 897, 1209, 1235, 1311, 1391, 1495, 1605, 1767, 2015, 2033, 2139, 2185, 2461, 2945, 3317, 3565, 3705, 4173, 4485, 5681, 6045, 6099, 6555, 6955, 7383, 7657, 8835, 9269, 9951, 10165, 10695, 12305, 13547, 16585, 17043, 20865, 22971, 26429, 27807, 28405, 30495, 31993, 36915, 38285, 40641, 43121, 46345, 46759, 49755, 63023, 67735, 76291, 79287, 85215, 95979, 114855, 129363, 132145, 139035, 140277, 159965, 176111, 189069, 203205, 215605, 228873, 233795, 315115, 381455, 396435, 479895, 528333, 607867, 646815, 701385, 819299, 880555, 945345, 991783, 1144365, 1449529, 1823601, 2457897, 2641665, 2975349, 3039335, 4096495, 4348587, 4958915, 7247645, 9118005, 12289485, 14876745, 18843877, 21742935, 56531631, 94219385]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 282658155 31 31 274725525 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 109 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*107^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*107^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 107 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 282658155 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 107))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 109^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 109^8 ≤ m := by
      rw [show 109^8=109^7*109 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 282658155*109^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 109 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 109) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=107) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*107^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (107^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 107)]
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
  have lim : 3*N*109^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 282658155 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*107^(h-1)*m
  have en : 3*N*m = 282658155*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 107) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (56531631*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 282658155*M = 56531631*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (56531631*M) := (show Odd 56531631 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 107 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (107, 1, false)] 109 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*107^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := caseK
