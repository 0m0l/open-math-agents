import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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

private def limit (N D : ℕ) := max 103 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*103*(3000000*103) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*103+1) ≤ N*u*(3000000*103) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*103+1) ≤ N*u^2*(3000000*103))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 103 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*103^3*(3000000*103)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*103 ≤ q := by omega
  have pp : 103 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*103 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 103^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<103) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 103^3 ≤ p^a*q^(b-1) := by
      have l : 103^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 103^3=103*103^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 103 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*103+1) ≤ N*p^a*(3000000*103) := by
    have t : D*(u+1)*(3000000*103+1) ≤ N*u*(3000000*103) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*103+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*103 ≤ q-3000000*103 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    103 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 103 n)
    (cap : 10^21 ≤ 3*(N*(103+2*n)^a)*(103+2*n) ∨
      D*(103+2*n)^2 ≤ N*(102+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 103+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (102+2*n) (by omega)
      rw [show 102+2*n+1 = 103+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (102+2*n)^2*x) eq
      have pos : 0 < (102+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-51) (by omega)
  rw [show 103+2*(k-51)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*103^2≤N*102^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*103^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*103^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*103^2) :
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
private lemma z_1_1_1_1_11_103 : safe 88936055 87736320 1 103 23 :=
  scan_sound 88936055 87736320 1 103 [(65,0),(3,0),(1353590249,19),(1461082639,18),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1803630109,13),(3,0),(1366000289,12),(7,0),(3,0),(115,0),(899574409,11),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 88936055 87736320 1 := block (n:=23) z_1_1_1_1_11_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_103 : safe 88936055 87736320 2 103 23 :=
  scan_sound 88936055 87736320 2 103 [(103969510675,0),(3,0),(65,0),(102347116267,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(30431624035,0),(3,0),(40753299211,0),(7,0),(3,0),(42453113203,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 88936055 87736320 2 := block (n:=23) z_1_1_1_1_12_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_103 : safe 88936055 87736320 3 103 23 :=
  scan_sound 88936055 87736320 3 103 [(65,0),(3,0),(4304964815537,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(25887712809757,0),(3,0),(23270065254617,0),(7,0),(3,0),(115,0),(6372892165009,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 88936055 87736320 3 := block (n:=23) z_1_1_1_1_13_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_103 : safe 88936055 87736320 4 103 23 :=
  scan_sound 88936055 87736320 4 103 [(1043109741577411,0),(3,0),(1984491783944275,0),(155,0),(3,0),(1753154514774307,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2370259888987747,0),(3,0),(2400822430634611,0),(7,0),(3,0),(505,0),(2820408752346067,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 88936055 87736320 4 := block (n:=23) z_1_1_1_1_14_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_103 : safe 88936055 87736320 5 103 11 :=
  scan_sound 88936055 87736320 5 103 [(1235,0),(3,0),(1235,0),(19786045393628959,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 88936055 87736320 5 := block (n:=11) z_1_1_1_1_15_103 (by decide)
private lemma b_1_1_1_1_16 : barrier 88936055 87736320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 88936055 87736320 [] := by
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
private lemma z_1_1_1_1_21_103 : safe 8982541555 8862228480 1 103 23 :=
  scan_sound 8982541555 8862228480 1 103 [(65,0),(3,0),(103600307509,0),(149474113379,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10358363993,0),(3,0),(50848919437,0),(7,0),(3,0),(115,0),(234653979989,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 8982541555 8862228480 1 := block (n:=23) z_1_1_1_1_21_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_103 : safe 8982541555 8862228480 2 103 23 :=
  scan_sound 8982541555 8862228480 2 103 [(18532564589591,0),(3,0),(65,0),(9447677572367,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(28463172918311,0),(3,0),(23950513271471,0),(7,0),(3,0),(31330613180663,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 8982541555 8862228480 2 := block (n:=23) z_1_1_1_1_22_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_103 : safe 8982541555 8862228480 3 103 23 :=
  scan_sound 8982541555 8862228480 3 103 [(65,0),(3,0),(2094317450489437,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(238746644656217,0),(3,0),(3367143917213029,0),(7,0),(3,0),(115,0),(4478331455079869,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 8982541555 8862228480 3 := block (n:=23) z_1_1_1_1_23_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_103 : safe 8982541555 8862228480 4 103 14 :=
  scan_sound 8982541555 8862228480 4 103 [(89183369007946247,0),(3,0),(84237739028389463,0),(155,0),(3,0),(184677784306874087,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(365214716658705191,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 8982541555 8862228480 4 := block (n:=14) z_1_1_1_1_24_103 (by decide)
private lemma b_1_1_1_1_25 : barrier 8982541555 8862228480 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 8982541555 8862228480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 8982541555 8862228480 [] := by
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

private lemma row_1_1_1_1 : certified 880555 860160 [101] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 19905247387 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_103 : safe 2757017705 2722567680 1 103 29 :=
  scan_sound 2757017705 2722567680 1 103 [(65,0),(3,0),(18731075831,0),(13811474449,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7652184643,0),(3,0),(32707235135,0),(7,0),(3,0),(115,0),(34099720279,0),(3,0),(11,0),(5,0),(3,0),(56953786889,0),(95,0),(3,0),(5,0),(35392556833,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2757017705 2722567680 1 := block (n:=29) z_1_1_1_2_11_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_103 : safe 2757017705 2722567680 2 103 29 :=
  scan_sound 2757017705 2722567680 2 103 [(1701272403085,0),(3,0),(65,0),(4968493012405,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1086544833085,0),(3,0),(5211572583829,0),(7,0),(3,0),(3517689002029,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(3506521825645,0),(3,0),(5,0),(1900900217173,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2757017705 2722567680 2 := block (n:=29) z_1_1_1_2_12_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_103 : safe 2757017705 2722567680 3 103 29 :=
  scan_sound 2757017705 2722567680 3 103 [(65,0),(3,0),(498558424922927,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(415384399484227,0),(3,0),(1012044330459143,0),(7,0),(3,0),(115,0),(285580289164879,0),(3,0),(11,0),(5,0),(3,0),(439153522126289,0),(1235,0),(3,0),(5,0),(523948168445977,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2757017705 2722567680 3 := block (n:=29) z_1_1_1_2_13_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_103 : safe 2757017705 2722567680 4 103 29 :=
  scan_sound 2757017705 2722567680 4 103 [(11257743279420637,0),(3,0),(33114377366516557,0),(155,0),(3,0),(62778562290271357,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(50437609561742653,0),(3,0),(145071522922736941,0),(7,0),(3,0),(505,0),(139590887420862925,0),(3,0),(11,0),(5,0),(3,0),(22613719121474893,0),(26017328318736541,0),(3,0),(5,0),(155,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2757017705 2722567680 4 := block (n:=29) z_1_1_1_2_14_103 (by decide)
private lemma b_1_1_1_2_15 : barrier 2757017705 2722567680 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 2757017705 2722567680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2757017705 2722567680 [] := by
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

private lemma row_1_1_1_2 : certified 27297205 26691840 [101] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 52613147129 (by decide)) (takeCase (fun _ => quick 5490081440773 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [101] := branch (takeCase (fun _ => quick 133434001021 (by decide)) (takeCase (fun _ => quick 40890109462841 (by decide)) (takeCase (fun _ => quick 3354284998665541 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [101] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [101] := branch (takeCase (fun _ => quick 307061491132861 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 101] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_103 : safe 2045529265 2021591040 1 103 34 :=
  scan_sound 2045529265 2021591040 1 103 [(65,0),(3,0),(30469786111,0),(12662270153,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(25391237099,0),(3,0),(22961622535,0),(7,0),(3,0),(115,0),(48063303263,0),(3,0),(11,0),(5,0),(3,0),(20741298433,0),(95,0),(3,0),(5,0),(48192713561,0),(3,0),(7,0),(19703981159,0),(3,0),(60951858019,0),(13,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 2045529265 2021591040 1 := block (n:=34) z_1_1_2_1_11_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_103 : safe 2045529265 2021591040 2 103 34 :=
  scan_sound 2045529265 2021591040 2 103 [(2934275791973,0),(3,0),(65,0),(2267873937485,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1293804894869,0),(3,0),(3798130650413,0),(7,0),(3,0),(6400364117765,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(7843029546053,0),(3,0),(5,0),(5817135157997,0),(3,0),(7,0),(95,0),(3,0),(7467851123429,0),(13,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 2045529265 2021591040 2 := block (n:=34) z_1_1_2_1_12_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_103 : safe 2045529265 2021591040 3 103 34 :=
  scan_sound 2045529265 2021591040 3 103 [(65,0),(3,0),(76958989107319,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(66035455865579,0),(3,0),(145254198656143,0),(7,0),(3,0),(115,0),(303995508439703,0),(3,0),(11,0),(5,0),(3,0),(754670493495433,0),(1235,0),(3,0),(5,0),(318861574695569,0),(3,0),(7,0),(852364617458351,0),(3,0),(1699563857857939,0),(13,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 2045529265 2021591040 3 := block (n:=34) z_1_1_2_1_13_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_103 : safe 2045529265 2021591040 4 103 34 :=
  scan_sound 2045529265 2021591040 4 103 [(24544446849447989,0),(3,0),(40730178593192741,0),(155,0),(3,0),(47150487797189333,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(30234967004594069,0),(3,0),(83083475737370117,0),(7,0),(3,0),(505,0),(313869327516581,0),(3,0),(11,0),(5,0),(3,0),(150345468379332389,0),(150732591570239477,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(247691227675213109,0),(13,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 2045529265 2021591040 4 := block (n:=34) z_1_1_2_1_14_103 (by decide)
private lemma b_1_1_2_1_15 : barrier 2045529265 2021591040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_16 : barrier 2045529265 2021591040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 2045529265 2021591040 [] := by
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

private lemma row_1_1_2_1 : certified 20252765 19819520 [101] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 20100051313 (by decide)) (takeCase (fun _ => quick 3998267349533 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 627835715 615024480 [101] := branch (takeCase (fun _ => quick 5157396299 (by decide)) (takeCase (fun _ => quick 751579313263 (by decide)) (takeCase (fun _ => quick 102485241363011 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [101] := branch (takeCase (fun _ => quick 4488885385547 (by decide)) (takeCase (fun _ => quick 839078099136047 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [101] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 101] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_1_3_1 : certified 465813595 455884800 [101] := branch (takeCase (fun _ => quick 842399539 (by decide)) (takeCase (fun _ => quick 704428895159 (by decide)) (takeCase (fun _ => quick 40823062881259 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [101] := branch (takeCase (fun _ => quick 190687572589 (by decide)) (takeCase (fun _ => quick 17272765370729 (by decide)) (takeCase (fun _ => quick 1307817510916789 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [101] := branch (takeCase (fun _ => quick 157639672714669 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 101] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [101] := branch (takeCase (fun _ => quick 83692603205 (by decide)) (takeCase (fun _ => quick 1097392408929 (by decide)) (takeCase (fun _ => quick 212997359967053 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [101] := branch (takeCase (fun _ => quick 148463542043 (by decide)) (takeCase (fun _ => quick 281373218311903 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 101] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 101] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [101] := branch (takeCase (fun _ => quick 13346206131701 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [101] := branch (takeCase (fun _ => quick 2048154931191659 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 101] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [101] := branch (takeCase (fun _ => quick 926603187971539 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 101] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 101] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 101] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_103 : safe 1689785045 1671376896 1 103 41 :=
  scan_sound 1689785045 1671376896 1 103 [(13,0),(3,0),(126968437139,0),(13837186453,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(107228418299,0),(7,0),(3,0),(23,0),(9143293555,0),(3,0),(11,0),(5,0),(3,0),(48508087661,0),(19,0),(3,0),(5,0),(22424147173,0),(3,0),(7,0),(104921470939,0),(3,0),(168182567207,0),(13,0),(3,0),(73312596821,0),(5,0),(3,0),(39593907275,0),(13,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1689785045 1671376896 1 := block (n:=41) z_1_2_1_1_11_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_103 : safe 1689785045 1671376896 2 103 41 :=
  scan_sound 1689785045 1671376896 2 103 [(7324474451713,0),(3,0),(13,0),(7978789568713,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(10906195543081,0),(7,0),(3,0),(21562666859809,0),(13,0),(3,0),(11,0),(5,0),(3,0),(31,0),(21037397959009,0),(3,0),(5,0),(24775292575465,0),(3,0),(7,0),(19,0),(3,0),(3702206163841,0),(13,0),(3,0),(314265844297,0),(5,0),(3,0),(27805079165449,0),(8898842169913,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1689785045 1671376896 2 := block (n:=41) z_1_2_1_1_12_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_103 : safe 1689785045 1671376896 3 103 41 :=
  scan_sound 1689785045 1671376896 3 103 [(65,0),(3,0),(91933177989803,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1423902527348963,0),(7,0),(3,0),(115,0),(134491448576587,0),(3,0),(11,0),(5,0),(3,0),(1009586161824341,0),(247,0),(3,0),(5,0),(158995202140093,0),(3,0),(7,0),(211689366281347,0),(3,0),(154595738058647,0),(13,0),(3,0),(225885747246989,0),(5,0),(3,0),(98958603436115,0),(13,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1689785045 1671376896 3 := block (n:=41) z_1_2_1_1_13_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_103 : safe 1689785045 1671376896 4 103 40 :=
  scan_sound 1689785045 1671376896 4 103 [(173875840172859025,0),(3,0),(131438179140116161,0),(31,0),(3,0),(144915030600844465,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(75483195711250465,0),(7,0),(3,0),(101,0),(469639598509364545,0),(3,0),(11,0),(5,0),(3,0),(701794690661350081,0),(26444856583193425,0),(3,0),(5,0),(31,0),(3,0),(7,0),(31,0),(3,0),(309050580704216977,0),(13,0),(3,0),(955106226631724641,0),(5,0),(3,0),(787582229664854497,0),(151955461153252417,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1689785045 1671376896 4 := block (n:=40) z_1_2_1_1_14_103 (by decide)
private lemma b_1_2_1_1_15 : barrier 1689785045 1671376896 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_1_16 : barrier 1689785045 1671376896 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1689785045 1671376896 [] := by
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

private lemma row_1_2_1_1 : certified 16730545 16386048 [101] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 130480148765 (by decide)) (takeCase (fun _ => quick 5296187606617 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [101] := branch (takeCase (fun _ => quick 16199641711 (by decide)) (takeCase (fun _ => quick 3103823923331 (by decide)) (takeCase (fun _ => quick 11910862286215 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [101] := branch (takeCase (fun _ => quick 4612019329327 (by decide)) (takeCase (fun _ => quick 423624560322179 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [101] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 101] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [101] := branch (takeCase (fun _ => quick 25096815287 (by decide)) (takeCase (fun _ => quick 2422446104299 (by decide)) (takeCase (fun _ => quick 276141481915151 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [101] := branch (takeCase (fun _ => quick 1168416569513 (by decide)) (takeCase (fun _ => quick 56652050367037 (by decide)) (takeCase (fun _ => quick 8572931863193777 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [101] := branch (takeCase (fun _ => quick 63697258356713 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 101] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [101] := branch (takeCase (fun _ => quick 137269020769 (by decide)) (takeCase (fun _ => quick 4724167918157 (by decide)) (takeCase (fun _ => quick 1096004839552969 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [101] := branch (takeCase (fun _ => quick 1236552927871 (by decide)) (takeCase (fun _ => quick 58980234125459 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [101] := branch (takeCase (fun _ => quick 4013032570782271 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 101] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [101] := branch (takeCase (fun _ => quick 4468199354951 (by decide)) (takeCase (fun _ => quick 845541965381947 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [101] := branch (takeCase (fun _ => quick 179136829148201 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 101] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 101] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [101] := branch (takeCase (fun _ => quick 1572949036503767 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 101] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 101] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 101] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_103 : safe 32105915855 31760547840 1 103 42 :=
  scan_sound 32105915855 31760547840 1 103 [(65,0),(3,0),(276111552641,0),(218480122039,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(537930810517,0),(3,0),(750375344249,0),(7,0),(3,0),(115,0),(31945317409,0),(3,0),(11,0),(5,0),(3,0),(912701934719,0),(95,0),(3,0),(5,0),(542358619687,0),(3,0),(7,0),(678196548121,0),(3,0),(554841298205,0),(13,0),(3,0),(744667102199,0),(5,0),(3,0),(577688637929,0),(11765,0),(3,0),(5,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 32105915855 31760547840 1 := block (n:=42) z_1_3_1_1_11_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_103 : safe 32105915855 31760547840 2 103 42 :=
  scan_sound 32105915855 31760547840 2 103 [(32300702308123,0),(3,0),(65,0),(18958097985331,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(75748840845547,0),(3,0),(45607619623507,0),(7,0),(3,0),(60569031543931,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(38988090445627,0),(3,0),(5,0),(60733182401683,0),(3,0),(7,0),(95,0),(3,0),(87226002673819,0),(13,0),(3,0),(133608885890995,0),(5,0),(3,0),(12637324835059,0),(905,0),(3,0),(5,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 32105915855 31760547840 2 := block (n:=42) z_1_3_1_1_12_103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_103 : safe 32105915855 31760547840 3 103 42 :=
  scan_sound 32105915855 31760547840 3 103 [(65,0),(3,0),(264426513387017,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7494612698601877,0),(3,0),(3031182992889329,0),(7,0),(3,0),(115,0),(15155717948163049,0),(3,0),(11,0),(5,0),(3,0),(14809720054915319,0),(1235,0),(3,0),(5,0),(4827690789360367,0),(3,0),(7,0),(24113728214015953,0),(3,0),(3159251811637997,0),(13,0),(3,0),(2014378664992223,0),(5,0),(3,0),(4747989460174529,0),(11765,0),(3,0),(5,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 32105915855 31760547840 3 := block (n:=42) z_1_3_1_1_13_103 (by decide)
private lemma b_1_3_1_1_14 : barrier 32105915855 31760547840 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_15 : barrier 32105915855 31760547840 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 32105915855 31760547840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 32105915855 31760547840 [] := by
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

private lemma row_1_3_1_1 : certified 317880355 311377920 [101] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 419800580111 (by decide)) (takeCase (fun _ => quick 3981575906659 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [101] := branch (takeCase (fun _ => quick 25513344181 (by decide)) (takeCase (fun _ => quick 1437794981393 (by decide)) (takeCase (fun _ => quick 1802169222916669 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [101] := branch (takeCase (fun _ => quick 98655258481141 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [101] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 101] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [101] := branch (takeCase (fun _ => quick 140379748685 (by decide)) (takeCase (fun _ => quick 3363537949385 (by decide)) (takeCase (fun _ => quick 1077660698585237 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [101] := branch (takeCase (fun _ => quick 4051942757651 (by decide)) (takeCase (fun _ => quick 389830946986135 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [101] := branch (takeCase (fun _ => quick 1090439438371667 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 101] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [101] := branch (takeCase (fun _ => quick 195354905659 (by decide)) (takeCase (fun _ => quick 141692045836319 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [101] := branch (takeCase (fun _ => quick 49623193100389 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 101] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [101] := branch (takeCase (fun _ => quick 53412301379453 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [101] := branch (takeCase (fun _ => quick 2263344635086307 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 101] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 101] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 101] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 101] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (capEnd (by decide)))))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [101] := branch (takeCase (fun _ => quick 521290558921 (by decide)) (takeCase (fun _ => quick 57092910481301 (by decide)) (takeCase (fun _ => quick 6082061747761009 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [101] := branch (takeCase (fun _ => quick 2756086938775 (by decide)) (takeCase (fun _ => quick 582018823055435 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [101] := branch (takeCase (fun _ => quick 114278744684119 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 101] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [101] := branch (takeCase (fun _ => quick 10216896637727 (by decide)) (takeCase (fun _ => quick 920449099390003 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [101] := branch (takeCase (fun _ => quick 257873124224801 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 101] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [101] := branch (takeCase (fun _ => quick 2478686402617 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [101] := branch (takeCase (fun _ => quick 698033827792039 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 101] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [101] := branch (takeCase (fun _ => quick 5671509311932463 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 101] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 101] := branch (capEnd (by decide))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [31, 101] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 101] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [101] := branch (takeCase (fun _ => quick 1437581119027 (by decide)) (takeCase (fun _ => quick 228072399990455 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [101] := branch (takeCase (fun _ => quick 26264791192429 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 101] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [101] := branch (takeCase (fun _ => quick 777029261381 (by decide)) (takeCase (fun _ => quick 1301496965399137 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [101] := branch (takeCase (fun _ => quick 1386157652325659 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 101] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [101] := branch (takeCase (fun _ => quick 1074530936621059 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 101] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 101] := branch (capEnd (by decide))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 101] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 101] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [101] := branch (takeCase (fun _ => quick 38178263604577 (by decide)) (takeCase (fun _ => quick 10343323112719181 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [101] := branch (takeCase (fun _ => quick 2965228119236863 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 101] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [101] := branch (takeCase (fun _ => quick 1583025879085895 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 101] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 101] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 101] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [101] := branch (takeCase (fun _ => quick 169272303485755 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 101] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 101] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 101] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 101] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 101] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 101] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 101] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 101] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 101] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 101] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_103 : safe 1156168715 1146839040 1 103 48 :=
  scan_sound 1156168715 1146839040 1 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(25425312337,0),(3,0),(11139027941,0),(7,0),(3,0),(115,0),(18372344173,0),(3,0),(11,0),(5,0),(3,0),(12628913843,0),(95,0),(3,0),(5,0),(31974003259,0),(3,0),(7,0),(1055217925,0),(3,0),(31366926137,0),(13,0),(3,0),(31154100683,0),(5,0),(3,0),(15701942933,0),(65,0),(3,0),(5,0),(11,0),(3,0),(3763420817,0),(28144368367,0),(3,0),(11940969059,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_199 : safe 1156168715 1146839040 1 199 25 :=
  scan_sound 1156168715 1146839040 1 199 [(45705154393,1),(3,0),(7,0),(5,0),(3,0),(11,0),(35265995701,0),(3,0),(5,0),(7,0),(3,0),(13,0),(34721852593,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(52067346113,0),(8651153695,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1156168715 1146839040 1 := block (n:=73) (join z_2_1_1_1_11_103 z_2_1_1_1_11_199) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_103 : safe 1156168715 1146839040 2 103 48 :=
  scan_sound 1156168715 1146839040 2 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2872240946479,0),(3,0),(2487381056887,0),(7,0),(3,0),(2002976800639,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(3593702282047,0),(3,0),(5,0),(3440941378231,0),(3,0),(7,0),(95,0),(3,0),(1211288309023,0),(13,0),(3,0),(1299538107223,0),(5,0),(3,0),(5428661207959,0),(4254115469671,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(1870980192175,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_199 : safe 1156168715 1146839040 2 199 25 :=
  scan_sound 1156168715 1146839040 2 199 [(6909575278303,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(7831210833007,0),(3,0),(8023192736695,0),(11273454652999,0),(3,0),(11043539213887,0),(5,0),(3,0),(95,0),(1788604187407,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1156168715 1146839040 2 := block (n:=73) (join z_2_1_1_1_12_103 z_2_1_1_1_12_199) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_103 : safe 1156168715 1146839040 3 103 48 :=
  scan_sound 1156168715 1146839040 3 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(213790402448209,0),(3,0),(88500238923005,0),(7,0),(3,0),(115,0),(17703440559253,0),(3,0),(11,0),(5,0),(3,0),(398337560394443,0),(1235,0),(3,0),(5,0),(428051595404899,0),(3,0),(7,0),(589822294490461,0),(3,0),(714377081988809,0),(13,0),(3,0),(920163533748371,0),(5,0),(3,0),(186003477592973,0),(65,0),(3,0),(5,0),(11,0),(3,0),(258804805257233,0),(857798675031151,0),(3,0),(1080330327732059,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_199 : safe 1156168715 1146839040 3 199 25 :=
  scan_sound 1156168715 1146839040 3 199 [(334215737399593,0),(3,0),(7,0),(5,0),(3,0),(11,0),(76201408326637,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2222650053897841,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(142424495621119,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1156168715 1146839040 3 := block (n:=73) (join z_2_1_1_1_13_103 z_2_1_1_1_13_199) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_103 : safe 1156168715 1146839040 4 103 47 :=
  scan_sound 1156168715 1146839040 4 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(14845031950994479,0),(3,0),(34004290949053567,0),(7,0),(3,0),(505,0),(5691018691341151,0),(3,0),(11,0),(5,0),(3,0),(95367994902828511,0),(103196266653804367,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(3904250701945615,0),(13,0),(3,0),(72637496860329535,0),(5,0),(3,0),(154321352197264063,0),(27362269487823967,0),(3,0),(5,0),(11,0),(3,0),(113161461553683247,0),(316511071243043119,0),(3,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1156168715 1146839040 4 := block (n:=47) z_2_1_1_1_14_103 (by decide)
private lemma b_2_1_1_1_15 : barrier 1156168715 1146839040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_16 : barrier 1156168715 1146839040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1156168715 1146839040 [] := by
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

private lemma row_2_1_1_1 : certified 11447215 11243520 [101] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 15288064259 (by decide)) (takeCase (fun _ => quick 2234327959879 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_103 : safe 35841230165 35587848960 1 103 48 :=
  scan_sound 35841230165 35587848960 1 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(557271727853,0),(95,0),(3,0),(5,0),(832800479845,0),(3,0),(7,0),(561283192411,0),(3,0),(239439672743,0),(13,0),(3,0),(541922240213,0),(5,0),(3,0),(511589783243,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1219973393231,0),(9071712049,0),(3,0),(118866613565,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_199 : safe 35841230165 35587848960 1 199 42 :=
  scan_sound 35841230165 35587848960 1 199 [(717693837703,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1348694756779,0),(3,0),(5,0),(7,0),(3,0),(13,0),(804891449647,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(683345919263,0),(486357085441,0),(3,0),(5,0),(13,0),(3,0),(1690918744835,0),(11,0),(3,0),(1719072803057,0),(7,0),(3,0),(1832327371079,0),(5,0),(3,0),(1273912392053,0),(1716253261567,0),(3,0),(5,0),(757699697773,0),(3,0),(1284404438681,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 35841230165 35587848960 1 := block (n:=90) (join z_2_1_1_2_11_103 z_2_1_1_2_11_199) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_103 : safe 35841230165 35587848960 2 103 48 :=
  scan_sound 35841230165 35587848960 2 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(155,0),(98950726836193,0),(3,0),(5,0),(157266558301033,0),(3,0),(7,0),(95,0),(3,0),(197920293659137,0),(13,0),(3,0),(126413887377865,0),(5,0),(3,0),(158511256600201,0),(156118149316537,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(244738016209009,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_199 : safe 35841230165 35587848960 2 199 42 :=
  scan_sound 35841230165 35587848960 2 199 [(196405827342145,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(44500708759729,0),(3,0),(19609656465001,0),(283123132291801,0),(3,0),(19026727973089,0),(5,0),(3,0),(95,0),(204198184576273,0),(3,0),(5,0),(13,0),(3,0),(371840691037849,0),(11,0),(3,0),(411349824369649,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(276345743835409,0),(3,0),(5,0),(95,0),(3,0),(157723990338433,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 35841230165 35587848960 2 := block (n:=90) (join z_2_1_1_2_12_103 z_2_1_1_2_12_199) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_103 : safe 35841230165 35587848960 3 103 48 :=
  scan_sound 35841230165 35587848960 3 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(11751092427165653,0),(1235,0),(3,0),(5,0),(4934265709863229,0),(3,0),(7,0),(20672298776075011,0),(3,0),(30014099247123479,0),(13,0),(3,0),(32558303712571661,0),(5,0),(3,0),(9016872352548563,0),(65,0),(3,0),(5,0),(11,0),(3,0),(27503847703048655,0),(38160804970457521,0),(3,0),(48918943664026949,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_199 : safe 35841230165 35587848960 3 199 42 :=
  scan_sound 35841230165 35587848960 3 199 [(49757177866558903,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4600742778468979,0),(3,0),(5,0),(7,0),(3,0),(13,0),(76864777813753711,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(38428845292002337,0),(3,0),(5,0),(13,0),(3,0),(68830878174810491,0),(11,0),(3,0),(27705803860876529,0),(7,0),(3,0),(85136952798675191,0),(5,0),(3,0),(39267758620756973,0),(40556966386547167,0),(3,0),(5,0),(17335720922571349,0),(3,0),(65,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 35841230165 35587848960 3 := block (n:=90) (join z_2_1_1_2_13_103 z_2_1_1_2_13_199) (by decide)
private lemma b_2_1_1_2_14 : barrier 35841230165 35587848960 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_15 : barrier 35841230165 35587848960 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 35841230165 35587848960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 35841230165 35587848960 [] := by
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

private lemma row_2_1_1_2 : certified 354863665 348900480 [101] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 524140982045 (by decide)) (takeCase (fun _ => quick 27892722664921 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [101] := branch (takeCase (fun _ => quick 4932687971377 (by decide)) (takeCase (fun _ => quick 506747877878237 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [101] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 101] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_103 : safe 26591880445 26425082880 1 103 48 :=
  scan_sound 26591880445 26425082880 1 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(349087171907,0),(3,0),(664535919919,0),(13,0),(3,0),(525462460525,0),(5,0),(3,0),(48849932851,0),(65,0),(3,0),(5,0),(11,0),(3,0),(195864229783,0),(341322109673,0),(3,0),(1010176318357,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_199 : safe 26591880445 26425082880 1 199 48 :=
  scan_sound 26591880445 26425082880 1 199 [(194789106191,0),(3,0),(7,0),(5,0),(3,0),(11,0),(840155196947,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1161246469751,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(105579036391,0),(1188547920953,0),(3,0),(5,0),(13,0),(3,0),(864858531499,0),(11,0),(3,0),(920055883945,0),(7,0),(3,0),(746061771727,0),(5,0),(3,0),(996186620941,0),(327135013319,0),(3,0),(5,0),(1259179330373,0),(3,0),(55492951825,0),(268742434955,0),(3,0),(7,0),(17,0),(3,0),(642400344373,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_295 : safe 26591880445 26425082880 1 295 12 :=
  scan_sound 26591880445 26425082880 1 295 [(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1397353472435,0),(3,0),(65,0),(1566028332017,0),(3,0),(1230767237341,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 26591880445 26425082880 1 := block (n:=108) (join z_2_1_2_1_11_103 (join z_2_1_2_1_11_199 z_2_1_2_1_11_295)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_103 : safe 26591880445 26425082880 2 103 48 :=
  scan_sound 26591880445 26425082880 2 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(95,0),(3,0),(106970784300089,0),(13,0),(3,0),(115859643272897,0),(5,0),(3,0),(92978270416001,0),(32435117474609,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(57740656751657,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_199 : safe 26591880445 26425082880 2 199 48 :=
  scan_sound 26591880445 26425082880 2 199 [(119143683626105,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(84487500830057,0),(3,0),(201323718838625,0),(264018599634257,0),(3,0),(147514172468249,0),(5,0),(3,0),(95,0),(152536716174281,0),(3,0),(5,0),(13,0),(3,0),(308489526299153,0),(11,0),(3,0),(330609539858345,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(107843920564169,0),(3,0),(5,0),(95,0),(3,0),(333657681961145,0),(419742531226961,0),(3,0),(7,0),(17,0),(3,0),(186898921272017,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_295 : safe 26591880445 26425082880 2 295 12 :=
  scan_sound 26591880445 26425082880 2 295 [(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(313124775310721,0),(3,0),(95,0),(429779174238329,0),(3,0),(227360210693153,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 26591880445 26425082880 2 := block (n:=108) (join z_2_1_2_1_12_103 (join z_2_1_2_1_12_199 z_2_1_2_1_12_295)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_103 : safe 26591880445 26425082880 3 103 48 :=
  scan_sound 26591880445 26425082880 3 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(8448677307531947,0),(3,0),(1837814429678623,0),(13,0),(3,0),(26256389925301477,0),(5,0),(3,0),(20949093434827771,0),(65,0),(3,0),(5,0),(11,0),(3,0),(15140228222429719,0),(17183085653196137,0),(3,0),(12643451624669533,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_199 : safe 26591880445 26425082880 3 199 48 :=
  scan_sound 26591880445 26425082880 3 199 [(40027671760435391,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4862629966607003,0),(3,0),(5,0),(7,0),(3,0),(13,0),(30692402449846967,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(34944086429008985,0),(3,0),(5,0),(13,0),(3,0),(69910056015758179,0),(11,0),(3,0),(22812683608825513,0),(7,0),(3,0),(2630779161993727,0),(5,0),(3,0),(58207095409854661,0),(34715444386571687,0),(3,0),(5,0),(35063090694124013,0),(3,0),(65,0),(106645139558802947,0),(3,0),(7,0),(17,0),(3,0),(505,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_295 : safe 26591880445 26425082880 3 295 12 :=
  scan_sound 26591880445 26425082880 3 295 [(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(505,0),(3,0),(65,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 26591880445 26425082880 3 := block (n:=108) (join z_2_1_2_1_13_103 (join z_2_1_2_1_13_199 z_2_1_2_1_13_295)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_103 : safe 26591880445 26425082880 4 103 1 :=
  scan_sound 26591880445 26425082880 4 103 [(0,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 26591880445 26425082880 4 := block (n:=1) z_2_1_2_1_14_103 (by decide)
private lemma b_2_1_2_1_15 : barrier 26591880445 26425082880 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 26591880445 26425082880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 26591880445 26425082880 [] := by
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

private lemma row_2_1_2_1 : certified 263285945 259069440 [101] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 328715773429 (by decide)) (takeCase (fun _ => quick 22971593961041 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [101] := branch (takeCase (fun _ => quick 61888357175 (by decide)) (takeCase (fun _ => quick 13831208624203 (by decide)) (takeCase (fun _ => quick 977021694426383 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [101] := branch (takeCase (fun _ => quick 151727681757719 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [101] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 101] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [101] := branch (takeCase (fun _ => quick 120096762943 (by decide)) (takeCase (fun _ => quick 5551203173843 (by decide)) (takeCase (fun _ => quick 246072460475863 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [101] := branch (takeCase (fun _ => quick 3317621563873 (by decide)) (takeCase (fun _ => quick 204742473296333 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [101] := branch (takeCase (fun _ => quick 2124225479034913 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 101] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [101] := branch (takeCase (fun _ => quick 2309996592665 (by decide)) (takeCase (fun _ => quick 84016140781477 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [101] := branch (takeCase (fun _ => quick 39545511909959 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 101] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [101] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [101] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 101] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [101] := branch (takeCase (fun _ => quick 407635362276233 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 101] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 101] := branch (capEnd (by decide))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [31, 101] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 101] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

private lemma row_2_2_1_1 : certified 217497085 214189056 [101] := branch (takeCase (fun _ => quick 1860771061 (by decide)) (takeCase (fun _ => quick 1518334658897 (by decide)) (takeCase (fun _ => quick 10432115634301 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [101] := branch (takeCase (fun _ => quick 85312882987 (by decide)) (takeCase (fun _ => quick 55074126511727 (by decide)) (takeCase (fun _ => quick 3294870036337507 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [101] := branch (takeCase (fun _ => quick 85582283750443 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [101] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 101] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [101] := branch (takeCase (fun _ => quick 309386196947 (by decide)) (takeCase (fun _ => quick 41031549932887 (by decide)) (takeCase (fun _ => quick 4137976619955851 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [101] := branch (takeCase (fun _ => quick 5887860292373 (by decide)) (takeCase (fun _ => quick 674907360682885 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [101] := branch (takeCase (fun _ => quick 2814271938260669 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 101] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [101] := branch (takeCase (fun _ => quick 1253641130149 (by decide)) (takeCase (fun _ => quick 54934833648449 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [101] := branch (takeCase (fun _ => quick 36736256551483 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 101] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [101] := branch (takeCase (fun _ => quick 31576614053795 (by decide)) (takeCase (fun _ => quick 10004451555005671 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [101] := branch (takeCase (fun _ => quick 4693016971725653 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 101] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [101] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 101] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 101] := branch (capEnd (by decide))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 101] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 101] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [101] := branch (takeCase (fun _ => quick 7839098839 (by decide)) (takeCase (fun _ => quick 8239456066955 (by decide)) (takeCase (fun _ => quick 750183698902831 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [101] := branch (takeCase (fun _ => quick 832656857929 (by decide)) (takeCase (fun _ => quick 248881656517397 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [101] := branch (takeCase (fun _ => quick 414557155739017 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 101] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [101] := branch (takeCase (fun _ => quick 657369902657 (by decide)) (takeCase (fun _ => quick 167839139706541 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [101] := branch (takeCase (fun _ => quick 16233057759263 (by decide)) (takeCase (fun _ => quick 1451668732944307 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 101] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [101] := branch (takeCase (fun _ => quick 27724883731303 (by decide)) (takeCase (fun _ => quick 1810235422640603 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [101] := branch (takeCase (fun _ => quick 401034168566713 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 101] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [101] := branch (takeCase (fun _ => quick 660157455218993 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 101] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 101] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 101] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [101] := branch (takeCase (fun _ => quick 1412793149869 (by decide)) (takeCase (fun _ => quick 264957002808233 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [101] := branch (takeCase (fun _ => quick 215972067435379 (by decide)) (takeCase (fun _ => quick 7101540106990487 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 101] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [101] := branch (takeCase (fun _ => quick 110036377111259 (by decide)) (takeCase (fun _ => quick 17202633420590911 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [101] := branch (takeCase (fun _ => quick 2404815043731701 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 101] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [101] := branch (takeCase (fun _ => quick 553744394310109 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 101] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 101] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 101] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [101] := branch (takeCase (fun _ => quick 12344804906815 (by decide)) (takeCase (fun _ => quick 2774177966200019 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [101] := branch (takeCase (fun _ => quick 684674349840097 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 101] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [101] := branch (takeCase (fun _ => quick 604207417517849 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 101] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 101] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 101] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [101] := branch (takeCase (fun _ => quick 419479919266213 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 101] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 101] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 101] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 101] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 101] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 101] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 101] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 101] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 101] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 101] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_103 : safe 15030193295 14915174400 1 103 48 :=
  scan_sound 15030193295 14915174400 1 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(125742847289,0),(7,0),(3,0),(115,0),(272936920801,0),(3,0),(11,0),(5,0),(3,0),(31992510911,0),(95,0),(3,0),(5,0),(398282621287,0),(3,0),(7,0),(309613364953,0),(3,0),(458744288477,0),(13,0),(3,0),(273059738423,0),(5,0),(3,0),(263606928041,0),(65,0),(3,0),(5,0),(11,0),(3,0),(13525144469,0),(146524171243,0),(3,0),(137582991407,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_199 : safe 15030193295 14915174400 1 199 31 :=
  scan_sound 15030193295 14915174400 1 199 [(247307054461,0),(3,0),(7,0),(5,0),(3,0),(11,0),(411771887689,0),(3,0),(5,0),(7,0),(3,0),(13,0),(473887838773,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(633277063301,0),(176729321179,0),(3,0),(5,0),(13,0),(3,0),(520854506129,0),(11,0),(3,0),(359589163307,0),(7,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 15030193295 14915174400 1 := block (n:=79) (join z_3_1_1_1_11_103 z_3_1_1_1_11_199) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_103 : safe 15030193295 14915174400 2 103 48 :=
  scan_sound 15030193295 14915174400 2 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(15046795751059,0),(7,0),(3,0),(14276009946811,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(6738340086139,0),(3,0),(5,0),(65704830075091,0),(3,0),(7,0),(95,0),(3,0),(67611839253211,0),(13,0),(3,0),(83150330522611,0),(5,0),(3,0),(77003135296819,0),(40654831406659,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(69640264887211,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_199 : safe 15030193295 14915174400 2 199 31 :=
  scan_sound 15030193295 14915174400 2 199 [(22285472670619,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(115621587348331,0),(3,0),(105303962799571,0),(154777198173859,0),(3,0),(20415146457211,0),(5,0),(3,0),(95,0),(60698660613259,0),(3,0),(5,0),(13,0),(3,0),(55045724030179,0),(11,0),(3,0),(26251293623851,0),(7,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 15030193295 14915174400 2 := block (n:=79) (join z_3_1_1_1_12_103 z_3_1_1_1_12_199) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_103 : safe 15030193295 14915174400 3 103 48 :=
  scan_sound 15030193295 14915174400 3 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(5518040285207729,0),(7,0),(3,0),(115,0),(2669410606298281,0),(3,0),(11,0),(5,0),(3,0),(6333880756934711,0),(1235,0),(3,0),(5,0),(1468470458725423,0),(3,0),(7,0),(5426688865685137,0),(3,0),(13762780126779053,0),(13,0),(3,0),(4986383434683167,0),(5,0),(3,0),(11004492592777601,0),(65,0),(3,0),(5,0),(11,0),(3,0),(685786274079509,0),(6506579149003627,0),(3,0),(7903072437742343,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_199 : safe 15030193295 14915174400 3 199 31 :=
  scan_sound 15030193295 14915174400 3 199 [(1315486374238861,0),(3,0),(7,0),(5,0),(3,0),(11,0),(19816888079008609,0),(3,0),(5,0),(7,0),(3,0),(13,0),(11624114839235317,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0),(19351994150339899,0),(3,0),(5,0),(13,0),(3,0),(6940732587644729,0),(11,0),(3,0),(777974245415723,0),(7,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 15030193295 14915174400 3 := block (n:=79) (join z_3_1_1_1_13_103 z_3_1_1_1_13_199) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_103 : safe 15030193295 14915174400 4 103 8 :=
  scan_sound 15030193295 14915174400 4 103 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 15030193295 14915174400 4 := block (n:=8) z_3_1_1_1_14_103 (by decide)
private lemma b_3_1_1_1_15 : barrier 15030193295 14915174400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 15030193295 14915174400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 15030193295 14915174400 [] := by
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

private lemma row_3_1_1_1 : certified 148813795 146227200 [101] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 58020870479 (by decide)) (takeCase (fun _ => quick 13710292075939 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [101] := branch (takeCase (fun _ => quick 59525197429 (by decide)) (takeCase (fun _ => quick 3052390049489 (by decide)) (takeCase (fun _ => quick 787249874924029 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [101] := branch (takeCase (fun _ => quick 71800586850229 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [101] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 101] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [101] := branch (takeCase (fun _ => quick 3501579533 (by decide)) (takeCase (fun _ => quick 5294107896713 (by decide)) (takeCase (fun _ => quick 157061013058133 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [101] := branch (takeCase (fun _ => quick 1894180727123 (by decide)) (takeCase (fun _ => quick 12887611735063 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [101] := branch (takeCase (fun _ => quick 1520923904744723 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 101] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [101] := branch (takeCase (fun _ => quick 963413114491 (by decide)) (takeCase (fun _ => quick 100803050071391 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [101] := branch (takeCase (fun _ => quick 16700198567461 (by decide)) (takeCase (fun _ => quick 2434611777760961 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 101] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [101] := branch (takeCase (fun _ => quick 30634028859197 (by decide)) (takeCase (fun _ => quick 718635940114937 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [101] := branch (takeCase (fun _ => quick 477596944361507 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 101] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [101] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 101] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 101] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 101] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [101] := branch (takeCase (fun _ => quick 8509204105 (by decide)) (takeCase (fun _ => quick 4560058257749 (by decide)) (takeCase (fun _ => quick 447605025633841 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [101] := branch (takeCase (fun _ => quick 1419169014103 (by decide)) (takeCase (fun _ => quick 66325654929035 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [101] := branch (takeCase (fun _ => quick 180762874347031 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 101] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [101] := branch (takeCase (fun _ => quick 1285150118495 (by decide)) (takeCase (fun _ => quick 128684219771251 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [101] := branch (takeCase (fun _ => quick 21602742825185 (by decide)) (takeCase (fun _ => quick 1261027481903293 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 101] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [101] := branch (takeCase (fun _ => quick 12923443471609 (by decide)) (takeCase (fun _ => quick 1376181158471429 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [101] := branch (takeCase (fun _ => quick 612071615335399 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 101] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [101] := branch (takeCase (fun _ => quick 423905288010095 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 101] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 101] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 101] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [101] := branch (takeCase (fun _ => quick 45067774579 (by decide)) (takeCase (fun _ => quick 43587448083959 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [101] := branch (takeCase (fun _ => quick 32827196625709 (by decide)) (takeCase (fun _ => quick 3367817588813609 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 101] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [101] := branch (takeCase (fun _ => quick 15063248537093 (by decide)) (takeCase (fun _ => quick 2460656885576993 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [101] := branch (takeCase (fun _ => quick 632763094158683 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 101] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [101] := branch (takeCase (fun _ => quick 7312095780931 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 101] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 101] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 101] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [101] := branch (takeCase (fun _ => quick 11972199798817 (by decide)) (takeCase (fun _ => quick 1720418789390093 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [101] := branch (takeCase (fun _ => quick 497417605949119 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 101] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [101] := branch (takeCase (fun _ => quick 108088534203527 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 101] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 101] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 101] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [101] := branch (takeCase (fun _ => quick 361915840066939 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 101] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 101] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 101] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 101] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 101] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 101] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 101] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 101] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 101] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 101] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [101] := branch (takeCase (fun _ => quick 36987561751 (by decide)) (takeCase (fun _ => quick 1530412284875 (by decide)) (takeCase (fun _ => quick 168800627654767 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [101] := branch (takeCase (fun _ => quick 36142695433 (by decide)) (takeCase (fun _ => quick 85245206429525 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [101] := branch (takeCase (fun _ => quick 718521260736073 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 101] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [101] := branch (takeCase (fun _ => quick 47203587329 (by decide)) (takeCase (fun _ => quick 43404462361709 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [101] := branch (takeCase (fun _ => quick 21540934513631 (by decide)) (takeCase (fun _ => quick 665881448493091 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 101] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [101] := branch (takeCase (fun _ => quick 19026588454567 (by decide)) (takeCase (fun _ => quick 1710900071674907 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [101] := branch (takeCase (fun _ => quick 336933185826937 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 101] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [101] := branch (takeCase (fun _ => quick 182572322920433 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 101] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 101] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 101] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [101] := branch (takeCase (fun _ => quick 1837396745581 (by decide)) (takeCase (fun _ => quick 75590341191785 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [101] := branch (takeCase (fun _ => quick 90748804034611 (by decide)) (takeCase (fun _ => quick 1719074320134647 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [101] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 101] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [101] := branch (takeCase (fun _ => quick 55039472447003 (by decide)) (takeCase (fun _ => quick 5420232371704447 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [101] := branch (takeCase (fun _ => quick 2371204447700357 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 101] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [101] := branch (takeCase (fun _ => quick 176519816806813 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 101] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 101] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 101] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [101] := branch (takeCase (fun _ => quick 699336864895 (by decide)) (takeCase (fun _ => quick 397402501343507 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [101] := branch (takeCase (fun _ => quick 61257529876897 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 101] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [101] := branch (takeCase (fun _ => quick 239093792098265 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 101] := branch (takeCase row_4_3_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 101] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 101] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [101] := branch (takeCase (fun _ => quick 860936861626213 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 101] := branch (takeCase row_4_4_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [101] := branch (takeCase (fun _ => quick 2895659054945507 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 101] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 101] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 101] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [101] := branch (takeCase (fun _ => quick 1730059650974119 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 101] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 101] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 101] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 101] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 101] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 101] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 101] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 101] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (capEnd (by decide))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [101] := branch (takeCase (fun _ => quick 367454107315 (by decide)) (takeCase (fun _ => quick 21893319871799 (by decide)) (takeCase (fun _ => quick 928843479312235 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [101] := branch (takeCase (fun _ => quick 7759608890605 (by decide)) (takeCase (fun _ => quick 1428532803295721 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [101] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 101] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [101] := branch (takeCase (fun _ => quick 977698032581 (by decide)) (takeCase (fun _ => quick 602631636039649 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [101] := branch (takeCase (fun _ => quick 330117179616923 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 101] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [101] := branch (takeCase (fun _ => quick 190871670745219 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 101] := branch (takeCase row_5_1_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [101] := branch (takeCase (fun _ => quick 2835832915372661 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 101] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 101] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 101] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [101] := branch (takeCase (fun _ => quick 44901996143329 (by decide)) (takeCase (fun _ => quick 1608612876874445 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [101] := branch (takeCase (fun _ => quick 949365885165055 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 101] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [101] := branch (takeCase (fun _ => quick 1048743249949127 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 101] := branch (takeCase row_5_2_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [101] := branch (takeCase (fun _ => quick 1177989978964945 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 101] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 101] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 101] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [101] := branch (takeCase (fun _ => quick 78529781045179 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [101] := branch (takeCase (fun _ => quick 4653954283395301 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 101] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [101] := branch (takeCase (fun _ => quick 955931706521597 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 101] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 101] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 101] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [101] := branch (takeCase (fun _ => quick 17231126221483705 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 101] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 101] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 101] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 101] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 101] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 101] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 101] := branch (takeCase row_5_6_1 (capEnd (by decide)))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 101] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (capEnd (by decide)))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [101] := branch (takeCase (fun _ => quick 5067939709375 (by decide)) (takeCase (fun _ => quick 377481631579475 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [101] := branch (takeCase (fun _ => quick 196517919441505 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 101] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [101] := branch (takeCase (fun _ => quick 49303784035481 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [101] := branch (takeCase (fun _ => quick 1623774083678279 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 101] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [101] := branch (takeCase (fun _ => quick 710897101313743 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 101] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 101] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 101] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [101] := branch (takeCase (fun _ => quick 592020061672741 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [101] := branch (takeCase (fun _ => quick 15351962549993851 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 101] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [101] := branch (takeCase (fun _ => quick 12109553695733027 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 101] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 101] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 101] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [101] := branch (takeCase (fun _ => quick 672239428664551 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 101] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 101] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 101] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 101] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 101] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (capEnd (by decide))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 101] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 101] := branch (takeCase row_6_5_1 (capEnd (by decide)))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 101] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 101] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 101] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [101] := branch (takeCase (fun _ => quick 67626491963899 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [101] := branch (takeCase (fun _ => quick 1367380012286629 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 101] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [101] := branch (takeCase (fun _ => quick 1751730754375613 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 101] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 101] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 101] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [101] := branch (takeCase (fun _ => quick 900416575814521 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 101] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 101] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 101] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (capEnd (by decide)))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 101] := branch (capEnd (by decide))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 101] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 101] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 101] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 101] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 101] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 101] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 101] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [101] := branch (takeCase (fun _ => quick 975743160322087 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 101] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 101] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 101] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 101] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 101] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 101] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 101] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 101] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 101] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 101] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 101] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 101] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 101] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 101] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 101] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 101] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 101] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 101] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 101] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 101] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 101] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 101] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 101] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 101] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 101] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 101] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 101] := branch (takeCase row_12_1 (capEnd (by decide)))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 31, 101] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 101] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 101] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 101] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 93, 95, 101, 115, 155, 195, 247, 285, 299, 303, 345, 403, 437, 465, 505, 589, 713, 741, 897, 1209, 1235, 1311, 1313, 1495, 1515, 1767, 1919, 2015, 2139, 2185, 2323, 2945, 3131, 3565, 3705, 3939, 4485, 5681, 5757, 6045, 6555, 6565, 6969, 7657, 8835, 9269, 9393, 9595, 10695, 11615, 13547, 15655, 17043, 19695, 22971, 24947, 27807, 28405, 28785, 30199, 34845, 38285, 40641, 40703, 44137, 46345, 46965, 59489, 67735, 72013, 74841, 85215, 90597, 114855, 122109, 124735, 132411, 139035, 150995, 176111, 178467, 203205, 203515, 216039, 220685, 297445, 360065, 374205, 452985, 528333, 573781, 610545, 662055, 773357, 880555, 892335, 936169, 1080195, 1368247, 1721343, 2320071, 2641665, 2808507, 2868905, 3866785, 4104741, 4680845, 6841235, 8606715, 11600355, 14042535, 17787211, 20523705, 53361633, 88936055]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 266808165 31 31 259609755 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 103 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*101^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*101^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 101 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 266808165 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 101))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 103^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 103^8 ≤ m := by
      rw [show 103^8=103^7*103 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 266808165*103^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 103 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 103) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=101) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*101^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (101^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 101)]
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
  have lim : 3*N*103^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 266808165 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*101^(h-1)*m
  have en : 3*N*m = 266808165*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 101) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (53361633*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 266808165*M = 53361633*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (53361633*M) := (show Odd 53361633 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 101 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (101, 1, false)] 103 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*101^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := caseK
