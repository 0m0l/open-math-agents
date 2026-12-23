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

private def limit (N D : ℕ) := max 91 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*91*(3000000*91) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*91+1) ≤ N*u*(3000000*91) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*91+1) ≤ N*u^2*(3000000*91))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 91 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*91^3*(3000000*91)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*91 ≤ q := by omega
  have pp : 91 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*91 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 91^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<91) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 91^3 ≤ p^a*q^(b-1) := by
      have l : 91^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 91^3=91*91^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 91 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*91+1) ≤ N*p^a*(3000000*91) := by
    have t : D*(u+1)*(3000000*91+1) ≤ N*u*(3000000*91) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*91+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*91 ≤ q-3000000*91 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    91 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 91 n)
    (cap : 10^21 ≤ 3*(N*(91+2*n)^a)*(91+2*n) ∨
      D*(91+2*n)^2 ≤ N*(90+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 91+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (90+2*n) (by omega)
      rw [show 90+2*n+1 = 91+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (90+2*n)^2*x) eq
      have pos : 0 < (90+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-45) (by omega)
  rw [show 91+2*(k-45)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*91^2≤N*90^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*91^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*91^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*91^2) :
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
private lemma z_1_1_1_1_11_91 : safe 78369395 77414400 1 91 37 :=
  scan_sound 78369395 77414400 1 91 [(7,0),(3,0),(5,0),(909576967,29),(3,0),(914024219,27),(65,0),(3,0),(94414517,23),(1145233891,23),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1570291417,17),(3,0),(1210322189,16),(7,0),(3,0),(115,0),(90500821,14),(3,0),(11,0),(5,0),(3,0),(180025931,12),(95,0),(3,0),(5,0),(1451493907,11),(3,0),(7,0),(475740973,10)] (by decide)
private lemma b_1_1_1_1_11 : barrier 78369395 77414400 1 := block (n:=37) z_1_1_1_1_11_91 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_91 : safe 78369395 77414400 2 91 37 :=
  scan_sound 78369395 77414400 2 91 [(7,0),(3,0),(5,0),(121880552551,0),(3,0),(56801939839,0),(138985405591,0),(3,0),(65,0),(51063101839,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(203469477031,0),(3,0),(30203455279,0),(7,0),(3,0),(216801151351,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(25299573559,0),(3,0),(5,0),(325086215791,0),(3,0),(7,0),(95,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 78369395 77414400 2 := block (n:=37) z_1_1_1_1_12_91 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_91 : safe 78369395 77414400 3 91 37 :=
  scan_sound 78369395 77414400 3 91 [(7,0),(3,0),(5,0),(5574444136903,0),(3,0),(4793459130899,0),(65,0),(3,0),(9732893959133,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9000996984793,0),(3,0),(27800079623909,0),(7,0),(3,0),(115,0),(31796909034301,0),(3,0),(11,0),(5,0),(3,0),(11012981757731,0),(1235,0),(3,0),(5,0),(20033986236283,0),(3,0),(7,0),(57538086711877,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 78369395 77414400 3 := block (n:=37) z_1_1_1_1_13_91 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_91 : safe 78369395 77414400 4 91 37 :=
  scan_sound 78369395 77414400 4 91 [(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(1005806943568519,0),(3,0),(990656459923159,0),(155,0),(3,0),(953571274288999,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2513466630355879,0),(3,0),(3467954164190839,0),(7,0),(3,0),(2669334259463239,0),(1704936843154519,0),(3,0),(11,0),(5,0),(3,0),(6477637886227159,0),(2683540188491719,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 78369395 77414400 4 := block (n:=37) z_1_1_1_1_14_91 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_91 : safe 78369395 77414400 5 91 19 :=
  scan_sound 78369395 77414400 5 91 [(7,0),(3,0),(5,0),(88042851406108807,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(67477997560938931,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 78369395 77414400 5 := block (n:=19) z_1_1_1_1_15_91 (by decide)
private lemma b_1_1_1_1_16 : barrier 78369395 77414400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 78369395 77414400 [] := by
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
private lemma z_1_1_1_1_21_91 : safe 6974876155 6890741760 1 91 38 :=
  scan_sound 6974876155 6890741760 1 91 [(7,0),(3,0),(5,0),(104281324127,0),(3,0),(62054438035,0),(65,0),(3,0),(140722695613,0),(23716383899,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(172732637825,0),(3,0),(102822149077,0),(7,0),(3,0),(115,0),(68468863709,0),(3,0),(11,0),(5,0),(3,0),(103275731779,0),(95,0),(3,0),(5,0),(210898546763,0),(3,0),(7,0),(10904852213,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 6974876155 6890741760 1 := block (n:=38) z_1_1_1_1_21_91 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_91 : safe 6974876155 6890741760 2 91 38 :=
  scan_sound 6974876155 6890741760 2 91 [(7,0),(3,0),(5,0),(11570715726527,0),(3,0),(10184653145495,0),(5036766127727,0),(3,0),(65,0),(7670776368167,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8403268656383,0),(3,0),(132340208327,0),(7,0),(3,0),(13136032652879,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(14196082099727,0),(3,0),(5,0),(19599358999559,0),(3,0),(7,0),(95,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 6974876155 6890741760 2 := block (n:=38) z_1_1_1_1_22_91 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_91 : safe 6974876155 6890741760 3 91 38 :=
  scan_sound 6974876155 6890741760 3 91 [(7,0),(3,0),(5,0),(1099912657651487,0),(3,0),(841764513900619,0),(65,0),(3,0),(890872870383397,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1622562370888577,0),(3,0),(782543153703277,0),(7,0),(3,0),(115,0),(665728412083589,0),(3,0),(11,0),(5,0),(3,0),(3907303349666779,0),(1235,0),(3,0),(5,0),(1101726522946547,0),(3,0),(7,0),(2436257172153293,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 6974876155 6890741760 3 := block (n:=38) z_1_1_1_1_23_91 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_91 : safe 6974876155 6890741760 4 91 23 :=
  scan_sound 6974876155 6890741760 4 91 [(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(38959683435789791,0),(3,0),(149684569363239599,0),(155,0),(3,0),(216488954764867007,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(210194805231688703,0),(3,0),(361989014741715791,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 6974876155 6890741760 4 := block (n:=23) z_1_1_1_1_24_91 (by decide)
private lemma b_1_1_1_1_25 : barrier 6974876155 6890741760 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 6974876155 6890741760 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 6974876155 6890741760 [] := by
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

private lemma row_1_1_1_1 : certified 880555 860160 [89] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 41645590039 (by decide)) (takeCase (fun _ => quick 10768802778095 (by decide)) (takeCase (fun _ => quick 606213985256839 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_91 : safe 2429451245 2402265600 1 91 44 :=
  scan_sound 2429451245 2402265600 1 91 [(7,0),(3,0),(5,0),(27928492057,0),(3,0),(47077555589,0),(65,0),(3,0),(14182616747,0),(37486627261,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(50143265287,0),(3,0),(7711309139,0),(7,0),(3,0),(115,0),(40007434891,0),(3,0),(11,0),(5,0),(3,0),(52864546901,0),(95,0),(3,0),(5,0),(43860657037,0),(3,0),(7,0),(70477933363,0),(3,0),(61977186527,0),(13,0),(3,0),(73341474173,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2429451245 2402265600 1 := block (n:=44) z_1_1_1_2_11_91 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_91 : safe 2429451245 2402265600 2 91 44 :=
  scan_sound 2429451245 2402265600 2 91 [(7,0),(3,0),(5,0),(3138369952441,0),(3,0),(1167358304929,0),(1548962814601,0),(3,0),(65,0),(1094243103889,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4766887004281,0),(3,0),(3381260533489,0),(7,0),(3,0),(8176714628521,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(10125163948009,0),(3,0),(5,0),(11406392506801,0),(3,0),(7,0),(95,0),(3,0),(3963030499081,0),(13,0),(3,0),(6693235879441,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2429451245 2402265600 2 := block (n:=44) z_1_1_1_2_12_91 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_91 : safe 2429451245 2402265600 3 91 44 :=
  scan_sound 2429451245 2402265600 3 91 [(7,0),(3,0),(5,0),(209269073901913,0),(3,0),(39946250502029,0),(65,0),(3,0),(231109746035843,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(669783830743303,0),(3,0),(30738531117179,0),(7,0),(3,0),(115,0),(1094148660398371,0),(3,0),(11,0),(5,0),(3,0),(394092114456701,0),(1235,0),(3,0),(5,0),(1389336067251493,0),(3,0),(7,0),(2035639766544667,0),(3,0),(1432700937468623,0),(13,0),(3,0),(1616322843073397,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2429451245 2402265600 3 := block (n:=44) z_1_1_1_2_13_91 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_91 : safe 2429451245 2402265600 4 91 39 :=
  scan_sound 2429451245 2402265600 4 91 [(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(37440181021167769,0),(3,0),(40579251536242249,0),(155,0),(3,0),(52179711329763769,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(50255065705606009,0),(3,0),(134726927755315369,0),(7,0),(3,0),(156829931828670169,0),(19978917039451849,0),(3,0),(11,0),(5,0),(3,0),(176743722064728649,0),(171352050613218649,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(171219718664870809,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2429451245 2402265600 4 := block (n:=39) z_1_1_1_2_14_91 (by decide)
private lemma b_1_1_1_2_15 : barrier 2429451245 2402265600 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 2429451245 2402265600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2429451245 2402265600 [] := by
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

private lemma row_1_1_1_2 : certified 27297205 26691840 [89] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 36962104097 (by decide)) (takeCase (fun _ => quick 3503822053129 (by decide)) (takeCase (fun _ => quick 151558339409201 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [89] := branch (takeCase (fun _ => quick 1319316409 (by decide)) (takeCase (fun _ => quick 25816538308961 (by decide)) (takeCase (fun _ => quick 487489932953929 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [89] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [89] := branch (takeCase (fun _ => quick 318549100699129 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 89] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_91 : safe 1802496085 1783756800 1 91 48 :=
  scan_sound 1802496085 1783756800 1 91 [(7,0),(3,0),(5,0),(29190275729,0),(3,0),(10465103773,0),(65,0),(3,0),(5717287699,0),(38885175317,1),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(15850937999,0),(3,0),(1859407483,0),(7,0),(3,0),(115,0),(9985904627,0),(3,0),(11,0),(5,0),(3,0),(5700309997,0),(95,0),(3,0),(5,0),(51523938149,0),(3,0),(7,0),(26305004891,0),(3,0),(13096789159,0),(13,0),(3,0),(39306120661,0),(5,0),(3,0),(52278581707,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_187 : safe 1802496085 1783756800 1 187 3 :=
  scan_sound 1802496085 1783756800 1 187 [(11,0),(3,0),(58475057743,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1802496085 1783756800 1 := block (n:=51) (join z_1_1_2_1_11_91 z_1_1_2_1_11_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_91 : safe 1802496085 1783756800 2 91 48 :=
  scan_sound 1802496085 1783756800 2 91 [(7,0),(3,0),(5,0),(2704954359857,0),(3,0),(2972375804633,0),(3000683095937,0),(3,0),(65,0),(1750137068873,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5673581015537,0),(3,0),(1177064925353,0),(7,0),(3,0),(2468504622497,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(8176737913313,0),(3,0),(5,0),(5819226897257,0),(3,0),(7,0),(95,0),(3,0),(3886185942017,0),(13,0),(3,0),(9324439533257,0),(5,0),(3,0),(10760790007433,0),(1091341414073,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_187 : safe 1802496085 1783756800 2 187 3 :=
  scan_sound 1802496085 1783756800 2 187 [(11,0),(3,0),(2015,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1802496085 1783756800 2 := block (n:=51) (join z_1_1_2_1_12_91 z_1_1_2_1_12_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_91 : safe 1802496085 1783756800 3 91 48 :=
  scan_sound 1802496085 1783756800 3 91 [(7,0),(3,0),(5,0),(291053199774161,0),(3,0),(29892185100133,0),(65,0),(3,0),(283626333462571,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(200182431214991,0),(3,0),(736315295732323,0),(7,0),(3,0),(115,0),(382573277654987,0),(3,0),(11,0),(5,0),(3,0),(359829292432597,0),(1235,0),(3,0),(5,0),(591866232194621,0),(3,0),(7,0),(1296828721143299,0),(3,0),(525104247819031,0),(13,0),(3,0),(410459848490509,0),(5,0),(3,0),(567543468124627,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_187 : safe 1802496085 1783756800 3 187 3 :=
  scan_sound 1802496085 1783756800 3 187 [(11,0),(3,0),(2256089082321103,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1802496085 1783756800 3 := block (n:=51) (join z_1_1_2_1_13_91 z_1_1_2_1_13_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_91 : safe 1802496085 1783756800 4 91 45 :=
  scan_sound 1802496085 1783756800 4 91 [(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(30344296877166353,0),(3,0),(14186824321828673,0),(155,0),(3,0),(20361949572001073,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(79296564278682353,0),(3,0),(23149660282386593,0),(7,0),(3,0),(93499962018843473,0),(82146844786320833,0),(3,0),(11,0),(5,0),(3,0),(142372286296105793,0),(61549659502105553,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(249095158353770513,0),(13,0),(3,0),(54338786387445473,0),(5,0),(3,0),(356364749401401953,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1802496085 1783756800 4 := block (n:=45) z_1_1_2_1_14_91 (by decide)
private lemma b_1_1_2_1_15 : barrier 1802496085 1783756800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_16 : barrier 1802496085 1783756800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1802496085 1783756800 [] := by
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

private lemma row_1_1_2_1 : certified 20252765 19819520 [89] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 5713371737 (by decide)) (takeCase (fun _ => quick 1160815094273 (by decide)) (takeCase (fun _ => quick 53586430851561 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 627835715 615024480 [89] := branch (takeCase (fun _ => quick 1938732143 (by decide)) (takeCase (fun _ => quick 189016733095 (by decide)) (takeCase (fun _ => quick 85287356967263 (by decide)) (takeCase (fun _ => quick 4889583034579735 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [89] := branch (takeCase (fun _ => quick 6560484342383 (by decide)) (takeCase (fun _ => quick 304973484859047 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [89] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 89] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_91 : safe 41457409955 41029632000 1 91 48 :=
  scan_sound 41457409955 41029632000 1 91 [(7,0),(3,0),(5,0),(75807597463,0),(3,0),(310045960811,0),(65,0),(3,0),(602338063973,0),(655277158579,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(215686686793,0),(3,0),(47738494781,0),(7,0),(3,0),(115,0),(802533743749,0),(3,0),(11,0),(5,0),(3,0),(551509891739,0),(95,0),(3,0),(5,0),(451383485923,0),(3,0),(7,0),(808616053597,0),(3,0),(299251010033,0),(13,0),(3,0),(979877771507,0),(5,0),(3,0),(228028518509,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_187 : safe 41457409955 41029632000 1 187 4 :=
  scan_sound 41457409955 41029632000 1 187 [(11,0),(3,0),(1540226640521,0),(1469162734327,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 41457409955 41029632000 1 := block (n:=52) (join z_1_1_3_1_11_91 z_1_1_3_1_11_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_91 : safe 41457409955 41029632000 2 91 48 :=
  scan_sound 41457409955 41029632000 2 91 [(7,0),(3,0),(5,0),(58271657068279,0),(3,0),(4694341012111,0),(34409269488679,0),(3,0),(65,0),(43919311651231,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(54501455426359,0),(3,0),(45020770194751,0),(7,0),(3,0),(153592112646919,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(6754255552711,0),(3,0),(5,0),(47589251315839,0),(3,0),(7,0),(95,0),(3,0),(212769965349799,0),(13,0),(3,0),(41166401123359,0),(5,0),(3,0),(108683726322271,0),(192860236728751,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_187 : safe 41457409955 41029632000 2 187 4 :=
  scan_sound 41457409955 41029632000 2 187 [(11,0),(3,0),(2015,0),(252231811430839,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 41457409955 41029632000 2 := block (n:=52) (join z_1_1_3_1_12_91 z_1_1_3_1_12_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_91 : safe 41457409955 41029632000 3 91 48 :=
  scan_sound 41457409955 41029632000 3 91 [(7,0),(3,0),(5,0),(358714980574807,0),(3,0),(6933030008266211,0),(65,0),(3,0),(2706282168465677,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(472566360486217,0),(3,0),(11605192910537621,0),(7,0),(3,0),(115,0),(18088598251522669,0),(3,0),(11,0),(5,0),(3,0),(9506065368125939,0),(1235,0),(3,0),(5,0),(19068887360974027,0),(3,0),(7,0),(24462332331604213,0),(3,0),(19468268352138497,0),(13,0),(3,0),(5253378711061883,0),(5,0),(3,0),(39665417802800549,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_187 : safe 41457409955 41029632000 3 187 4 :=
  scan_sound 41457409955 41029632000 3 187 [(11,0),(3,0),(34600482408261641,0),(12152299467874423,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 41457409955 41029632000 3 := block (n:=52) (join z_1_1_3_1_13_91 z_1_1_3_1_13_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_91 : safe 41457409955 41029632000 4 91 3 :=
  scan_sound 41457409955 41029632000 4 91 [(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 41457409955 41029632000 4 := block (n:=3) z_1_1_3_1_14_91 (by decide)
private lemma b_1_1_3_1_15 : barrier 41457409955 41029632000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 41457409955 41029632000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 41457409955 41029632000 [] := by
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

private lemma row_1_1_3_1 : certified 465813595 455884800 [89] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 48758230799 (by decide)) (takeCase (fun _ => quick 52767395028391 (by decide)) (takeCase (fun _ => quick 638759711362559 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [89] := branch (takeCase (fun _ => quick 223646440681 (by decide)) (takeCase (fun _ => quick 14137234935569 (by decide)) (takeCase (fun _ => quick 116644603511161 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [89] := branch (takeCase (fun _ => quick 161846731508521 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 430188637067995 421457747558400 [89] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 89] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [89] := branch (takeCase (fun _ => quick 158030692577 (by decide)) (takeCase (fun _ => quick 15232871240649 (by decide)) (takeCase (fun _ => quick 25239900031217 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [89] := branch (takeCase (fun _ => quick 4467813443327 (by decide)) (takeCase (fun _ => quick 158733584989975 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 319172214598835 312695516117600 [89] := branch (takeCase (fun _ => quick 3909128259860927 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 89] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 89] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [89] := branch (takeCase (fun _ => quick 44986071708113 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [89] := branch (takeCase (fun _ => quick 2830236857948303 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 89] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [89] := branch (takeCase (fun _ => quick 1316437235613271 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 89] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 89] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 89] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_91 : safe 1489018505 1474744320 1 91 48 :=
  scan_sound 1489018505 1474744320 1 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(25021228823,0),(26104516849,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(26029957727,0),(7,0),(3,0),(115,0),(12046369399,0),(3,0),(11,0),(5,0),(3,0),(37981238249,0),(95,0),(3,0),(5,0),(28414791169,0),(3,0),(7,0),(15440609215,0),(3,0),(29955978011,0),(13,0),(3,0),(37642754993,0),(5,0),(3,0),(9618084719,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_187 : safe 1489018505 1474744320 1 187 11 :=
  scan_sound 1489018505 1474744320 1 187 [(11,0),(3,0),(25784198051,0),(22769242333,0),(3,0),(26795535353,0),(57710776699,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1489018505 1474744320 1 := block (n:=59) (join z_1_2_1_1_11_91 z_1_2_1_1_11_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_91 : safe 1489018505 1474744320 2 91 48 :=
  scan_sound 1489018505 1474744320 2 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(630006728725,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1755322312693,0),(7,0),(3,0),(534481474957,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(6606696453325,0),(3,0),(5,0),(5699528608693,0),(3,0),(7,0),(95,0),(3,0),(6030022112365,0),(13,0),(3,0),(2085852152725,0),(5,0),(3,0),(7385881417813,0),(8752204725445,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_187 : safe 1489018505 1474744320 2 187 11 :=
  scan_sound 1489018505 1474744320 2 187 [(11,0),(3,0),(2015,0),(7010007161629,0),(3,0),(95,0),(949373197741,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1489018505 1474744320 2 := block (n:=59) (join z_1_2_1_1_12_91 z_1_2_1_1_12_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_91 : safe 1489018505 1474744320 3 91 48 :=
  scan_sound 1489018505 1474744320 3 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(234649266416207,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(352117546585127,0),(7,0),(3,0),(115,0),(504042236055919,0),(3,0),(11,0),(5,0),(3,0),(37623313321649,0),(1235,0),(3,0),(5,0),(295736730251257,0),(3,0),(7,0),(967086809530183,0),(3,0),(571920789541067,0),(13,0),(3,0),(698169658995593,0),(5,0),(3,0),(1432433276389079,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_187 : safe 1489018505 1474744320 3 187 11 :=
  scan_sound 1489018505 1474744320 3 187 [(11,0),(3,0),(863375625824291,0),(665237520160093,0),(3,0),(1890324352725857,0),(2137670139896299,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1489018505 1474744320 3 := block (n:=59) (join z_1_2_1_1_13_91 z_1_2_1_1_13_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_91 : safe 1489018505 1474744320 4 91 48 :=
  scan_sound 1489018505 1474744320 4 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(25649305796404909,0),(155,0),(3,0),(19802706668164573,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(5539071932923021,0),(7,0),(3,0),(64482125818931581,0),(95166595045157677,0),(3,0),(11,0),(5,0),(3,0),(80525439805858477,0),(71404890886795261,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(56827721790865213,0),(13,0),(3,0),(72698140202249677,0),(5,0),(3,0),(137647134640290637,0),(228239661049417261,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1489018505 1474744320 4 := block (n:=48) z_1_2_1_1_14_91 (by decide)
private lemma b_1_2_1_1_15 : barrier 1489018505 1474744320 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_1_16 : barrier 1489018505 1474744320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1489018505 1474744320 [] := by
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

private lemma row_1_2_1_1 : certified 16730545 16386048 [89] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 121024452581 (by decide)) (takeCase (fun _ => quick 721985260141 (by decide)) (takeCase (fun _ => quick 959192791418933 (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_91 : safe 46159573655 45763159680 1 91 48 :=
  scan_sound 46159573655 45763159680 1 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(494412813761,0),(7,0),(3,0),(115,0),(224960041129,0),(3,0),(11,0),(5,0),(3,0),(924873029879,0),(95,0),(3,0),(5,0),(557461920991,0),(3,0),(7,0),(1060382555233,0),(3,0),(965270710661,0),(13,0),(3,0),(1237163007023,0),(5,0),(3,0),(484549694129,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_187 : safe 46159573655 45763159680 1 187 23 :=
  scan_sound 46159573655 45763159680 1 187 [(11,0),(3,0),(366701542397,0),(244438963843,0),(3,0),(1503189384167,0),(559112808229,0),(3,0),(7,0),(5,0),(3,0),(11,0),(421994590033,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1672117847965,0),(3,0),(95,0),(115,0),(3,0)] (by decide)
private lemma b_1_2_1_2_11 : barrier 46159573655 45763159680 1 := block (n:=71) (join z_1_2_1_2_11_91 z_1_2_1_2_11_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_91 : safe 46159573655 45763159680 2 91 48 :=
  scan_sound 46159573655 45763159680 2 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(118551876879979,0),(7,0),(3,0),(43196526173011,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(130139049442963,0),(3,0),(5,0),(14212632862891,0),(3,0),(7,0),(95,0),(3,0),(254237012389747,0),(13,0),(3,0),(130672240965067,0),(5,0),(3,0),(65144033750923,0),(142278404473627,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_187 : safe 46159573655 45763159680 2 187 23 :=
  scan_sound 46159573655 45763159680 2 187 [(11,0),(3,0),(2015,0),(174254574384451,0),(3,0),(95,0),(288470863658419,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(286243954342915,0),(3,0),(394373013667627,0),(110099642275963,0),(3,0)] (by decide)
private lemma b_1_2_1_2_12 : barrier 46159573655 45763159680 2 := block (n:=71) (join z_1_2_1_2_12_91 z_1_2_1_2_12_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_91 : safe 46159573655 45763159680 3 91 48 :=
  scan_sound 46159573655 45763159680 3 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(20389270847060729,0),(7,0),(3,0),(115,0),(20677784178829489,0),(3,0),(11,0),(5,0),(3,0),(4930378079116079,0),(1235,0),(3,0),(5,0),(4913675617839847,0),(3,0),(7,0),(9087430313976793,0),(3,0),(20875056258838997,0),(13,0),(3,0),(34225748070584663,0),(5,0),(3,0),(19343460744695369,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_187 : safe 46159573655 45763159680 3 187 23 :=
  scan_sound 46159573655 45763159680 3 187 [(11,0),(3,0),(31373717289994109,0),(5640145192480003,0),(3,0),(31357858626150527,0),(49786716461135029,0),(3,0),(7,0),(5,0),(3,0),(11,0),(57324592355315497,0),(3,0),(5,0),(7,0),(3,0),(13,0),(12581449541916253,0),(3,0),(95,0),(1495,0),(3,0)] (by decide)
private lemma b_1_2_1_2_13 : barrier 46159573655 45763159680 3 := block (n:=71) (join z_1_2_1_2_13_91 z_1_2_1_2_13_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_14_91 : safe 46159573655 45763159680 4 91 2 :=
  scan_sound 46159573655 45763159680 4 91 [(7,0),(3,0)] (by decide)
private lemma b_1_2_1_2_14 : barrier 46159573655 45763159680 4 := block (n:=2) z_1_2_1_2_14_91 (by decide)
private lemma b_1_2_1_2_15 : barrier 46159573655 45763159680 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_2_16 : barrier 46159573655 45763159680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_2_1 : certified 46159573655 45763159680 [] := by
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

private lemma row_1_2_1_2 : certified 518646895 508479552 [89] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ => quick 427351209851 (by decide)) (takeCase (fun _ => quick 1636758251251 (by decide)) (takeCase (fun _ => quick 306609261570155 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [89] := branch (takeCase (fun _ => quick 377959752451 (by decide)) (takeCase (fun _ => quick 295542392436539 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [89] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 89] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_91 : safe 34247425615 33980567040 1 91 48 :=
  scan_sound 34247425615 33980567040 1 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(400620737785,0),(7,0),(3,0),(115,0),(379714716833,0),(3,0),(11,0),(5,0),(3,0),(57755761663,0),(95,0),(3,0),(5,0),(902205888935,0),(3,0),(7,0),(245421180569,0),(3,0),(953012650909,0),(13,0),(3,0),(837464014711,0),(5,0),(3,0),(189313689193,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_187 : safe 34247425615 33980567040 1 187 35 :=
  scan_sound 34247425615 33980567040 1 187 [(11,0),(3,0),(431900279893,0),(1236197337899,0),(3,0),(1284163727983,0),(1177068209213,0),(3,0),(7,0),(5,0),(3,0),(11,0),(777857192969,0),(3,0),(5,0),(7,0),(3,0),(13,0),(792196864757,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(469365593413,0),(1434353698331,0),(3,0),(5,0),(13,0),(3,0),(572667440209,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 34247425615 33980567040 1 := block (n:=83) (join z_1_2_2_1_11_91 z_1_2_2_1_11_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_91 : safe 34247425615 33980567040 2 91 48 :=
  scan_sound 34247425615 33980567040 2 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(44188689858515,0),(7,0),(3,0),(10105566178811,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(74450211136187,0),(3,0),(5,0),(2262575633939,0),(3,0),(7,0),(95,0),(3,0),(73826107882523,0),(13,0),(3,0),(132018754524467,0),(5,0),(3,0),(196917152733299,0),(221096470587779,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_187 : safe 34247425615 33980567040 2 187 35 :=
  scan_sound 34247425615 33980567040 2 187 [(11,0),(3,0),(2015,0),(59905130325227,0),(3,0),(95,0),(228595306775771,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(100410672879275,0),(3,0),(44448349695251,0),(211753385966051,0),(3,0),(353798119964603,0),(5,0),(3,0),(95,0),(257988447016907,0),(3,0),(5,0),(13,0),(3,0),(404610788619299,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 34247425615 33980567040 2 := block (n:=83) (join z_1_2_2_1_12_91 z_1_2_2_1_12_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_91 : safe 34247425615 33980567040 3 91 48 :=
  scan_sound 34247425615 33980567040 3 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(9862379707874929,0),(7,0),(3,0),(115,0),(13416427833018473,0),(3,0),(11,0),(5,0),(3,0),(13409952644793463,0),(1235,0),(3,0),(5,0),(12005925680296559,0),(3,0),(7,0),(19029513633904721,0),(3,0),(18313685311730029,0),(13,0),(3,0),(18952594390666591,0),(5,0),(3,0),(9890034012370753,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_187 : safe 34247425615 33980567040 3 187 35 :=
  scan_sound 34247425615 33980567040 3 187 [(11,0),(3,0),(23384635100017621,0),(22536550529938091,0),(3,0),(42677590548163399,0),(37563855851003213,0),(3,0),(7,0),(5,0),(3,0),(11,0),(36201974274390305,0),(3,0),(5,0),(7,0),(3,0),(13,0),(5471437556581301,0),(3,0),(95,0),(1495,0),(3,0),(5785,0),(5,0),(3,0),(65,0),(62544292034072699,0),(3,0),(5,0),(13,0),(3,0),(36538789253768953,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 34247425615 33980567040 3 := block (n:=83) (join z_1_2_2_1_13_91 z_1_2_2_1_13_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_91 : safe 34247425615 33980567040 4 91 5 :=
  scan_sound 34247425615 33980567040 4 91 [(7,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 34247425615 33980567040 4 := block (n:=5) z_1_2_2_1_14_91 (by decide)
private lemma b_1_2_2_1_15 : barrier 34247425615 33980567040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 34247425615 33980567040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 34247425615 33980567040 [] := by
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

private lemma row_1_2_2_1 : certified 384802535 377561856 [89] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 886093468003 (by decide)) (takeCase (fun _ => quick 6672879266843 (by decide)) (takeCase (fun _ => quick 18245393874484627 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [89] := branch (takeCase (fun _ => quick 55075516133 (by decide)) (takeCase (fun _ => quick 15581738491861 (by decide)) (takeCase (fun _ => quick 683240888356133 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [89] := branch (takeCase (fun _ => quick 156543344179877 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 355373221925735 349049517320448 [89] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 89] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [89] := branch (takeCase (fun _ => quick 122873282509 (by decide)) (takeCase (fun _ => quick 9075134426261 (by decide)) (takeCase (fun _ => quick 394703116641949 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [89] := branch (takeCase (fun _ => quick 1475951748499 (by decide)) (takeCase (fun _ => quick 302974654019147 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [89] := branch (takeCase (fun _ => quick 2525243443602259 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 89] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [89] := branch (takeCase (fun _ => quick 465259499963 (by decide)) (takeCase (fun _ => quick 817354880983603 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [89] := branch (takeCase (fun _ => quick 77929475033909 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 89] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 89] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [89] := branch (takeCase (fun _ => quick 82503920338187 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 89] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 89] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 89] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_91 : safe 28291351595 28024012800 1 91 48 :=
  scan_sound 28291351595 28024012800 1 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(467957056877,0),(399414727531,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(42440307697,0),(3,0),(704136943109,0),(7,0),(3,0),(115,0),(760384645261,0),(3,0),(11,0),(5,0),(3,0),(805273236371,0),(95,0),(3,0),(5,0),(577675248667,0),(3,0),(7,0),(622293348133,0),(3,0),(255124599257,0),(13,0),(3,0),(215368938923,0),(5,0),(3,0),(30612267701,0),(11765,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_187 : safe 28291351595 28024012800 1 187 13 :=
  scan_sound 28291351595 28024012800 1 187 [(11,0),(3,0),(463926845489,0),(198800918863,0),(3,0),(28839435587,0),(626883388921,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1019852552149,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 28291351595 28024012800 1 := block (n:=61) (join z_1_3_1_1_11_91 z_1_3_1_1_11_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_91 : safe 28291351595 28024012800 2 91 48 :=
  scan_sound 28291351595 28024012800 2 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(4901233388599,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(30950539367311,0),(3,0),(47546037745879,0),(7,0),(3,0),(23569401984991,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(110929366270879,0),(3,0),(5,0),(103499250380311,0),(3,0),(7,0),(95,0),(3,0),(57759185881471,0),(13,0),(3,0),(153140163732151,0),(5,0),(3,0),(64122493973239,0),(905,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_187 : safe 28291351595 28024012800 2 187 13 :=
  scan_sound 28291351595 28024012800 2 187 [(11,0),(3,0),(2015,0),(120829799251471,0),(3,0),(95,0),(44580989575999,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 28291351595 28024012800 2 := block (n:=61) (join z_1_3_1_1_12_91 z_1_3_1_1_12_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_91 : safe 28291351595 28024012800 3 91 48 :=
  scan_sound 28291351595 28024012800 3 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(1727792771796053,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(253101018473713,0),(3,0),(5979287831907869,0),(7,0),(3,0),(115,0),(7602619082665141,0),(3,0),(11,0),(5,0),(3,0),(7928107052480171,0),(1235,0),(3,0),(5,0),(17578599025019203,0),(3,0),(7,0),(19333844519301757,0),(3,0),(13578325884662633,0),(13,0),(3,0),(15492000456739187,0),(5,0),(3,0),(22459220033330861,0),(11765,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_187 : safe 28291351595 28024012800 3 187 13 :=
  scan_sound 28291351595 28024012800 3 187 [(11,0),(3,0),(8681526506346929,0),(9180894074544847,0),(3,0),(33284181813982523,0),(26658161905189321,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2581508224985869,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 28291351595 28024012800 3 := block (n:=61) (join z_1_3_1_1_13_91 z_1_3_1_1_13_187) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_91 : safe 28291351595 28024012800 4 91 7 :=
  scan_sound 28291351595 28024012800 4 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 28291351595 28024012800 4 := block (n:=7) z_1_3_1_1_14_91 (by decide)
private lemma b_1_3_1_1_15 : barrier 28291351595 28024012800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 28291351595 28024012800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 28291351595 28024012800 [] := by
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

private lemma row_1_3_1_1 : certified 317880355 311377920 [89] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 349728116519 (by decide)) (takeCase (fun _ => quick 28232596691839 (by decide)) (takeCase (fun _ => quick 3160775660748695 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [89] := branch (takeCase (fun _ => quick 139691491729 (by decide)) (takeCase (fun _ => quick 6131229940217 (by decide)) (takeCase (fun _ => quick 1108927706513569 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [89] := branch (takeCase (fun _ => quick 90046488469969 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [89] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 89] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [89] := branch (takeCase (fun _ => quick 105037857353 (by decide)) (takeCase (fun _ => quick 5852757371761 (by decide)) (takeCase (fun _ => quick 963254498277593 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [89] := branch (takeCase (fun _ => quick 3421538179223 (by decide)) (takeCase (fun _ => quick 303607783039087 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [89] := branch (takeCase (fun _ => quick 2578941625750103 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 89] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [89] := branch (takeCase (fun _ => quick 720123477151 (by decide)) (takeCase (fun _ => quick 250396138194359 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [89] := branch (takeCase (fun _ => quick 82276193358721 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 89] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [89] := branch (takeCase (fun _ => quick 48331213612217 (by decide)) (takeCase (fun _ => quick 1285753332646753 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [89] := branch (takeCase (fun _ => quick 1741103801364647 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 89] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 89] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 89] := branch (capEnd (by decide))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [31, 89] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 89] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [89] := branch (takeCase (fun _ => quick 20827545877 (by decide)) (takeCase (fun _ => quick 46641745764125 (by decide)) (takeCase (fun _ => quick 522942020615269 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [89] := branch (takeCase (fun _ => quick 3127694166475 (by decide)) (takeCase (fun _ => quick 210911527349507 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [89] := branch (takeCase (fun _ => quick 1580805574017931 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 89] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [89] := branch (takeCase (fun _ => quick 1375077064115 (by decide)) (takeCase (fun _ => quick 393207270009579 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [89] := branch (takeCase (fun _ => quick 63072681736829 (by decide)) (takeCase (fun _ => quick 32237164031225845 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 89] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [89] := branch (takeCase (fun _ => quick 25769699728069 (by decide)) (takeCase (fun _ => quick 659674192638029 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [89] := branch (takeCase (fun _ => quick 249011369137819 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 89] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [89] := branch (takeCase (fun _ => quick 728271103736195 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 89] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [31, 89] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 89] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [89] := branch (takeCase (fun _ => quick 1091852492599 (by decide)) (takeCase (fun _ => quick 42852708968975 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [89] := branch (takeCase (fun _ => quick 25008898156009 (by decide)) (takeCase (fun _ => quick 2647880207272721 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 89] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [89] := branch (takeCase (fun _ => quick 39051926398433 (by decide)) (takeCase (fun _ => quick 1431248230300873 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [89] := branch (takeCase (fun _ => quick 972694271842943 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 89] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [89] := branch (takeCase (fun _ => quick 908543230805191 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 89] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 89] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 89] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [89] := branch (takeCase (fun _ => quick 26479807094989 (by decide)) (takeCase (fun _ => quick 15274179567064469 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [89] := branch (takeCase (fun _ => quick 148079360767507 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 89] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [89] := branch (takeCase (fun _ => quick 768004326358715 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 89] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 89] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 89] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [89] := branch (takeCase (fun _ => quick 4427240155039 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 89] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 89] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 89] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 89] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 89] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 89] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 89] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 89] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 89] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 89] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_91 : safe 1018802135 1011916800 1 91 48 :=
  scan_sound 1018802135 1011916800 1 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(10579637687,0),(95,0),(3,0),(5,0),(1697712799,0),(3,0),(7,0),(26656260001,0),(3,0),(27879228869,0),(13,0),(3,0),(26280602351,0),(5,0),(3,0),(19592755697,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_187 : safe 1018802135 1011916800 1 187 48 :=
  scan_sound 1018802135 1011916800 1 187 [(11,0),(3,0),(14458235453,0),(18469327171,0),(3,0),(2324850599,0),(22973064037,0),(3,0),(7,0),(5,0),(3,0),(11,0),(38317606033,0),(3,0),(5,0),(7,0),(3,0),(13,0),(27891703261,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(47444934317,1),(21520665523,0),(3,0),(5,0),(13,0),(3,0),(46657032473,0),(11,0),(3,0),(35834462339,0),(7,0),(3,0),(46384273061,0),(5,0),(3,0),(11683320527,0),(38735883853,0),(3,0),(5,0),(168781879,0),(3,0),(20514189563,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_283 : safe 1018802135 1011916800 1 283 7 :=
  scan_sound 1018802135 1011916800 1 283 [(33077171641,0),(3,0),(7,0),(17,0),(3,0),(4402017671,0),(5,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1018802135 1011916800 1 := block (n:=103) (join z_2_1_1_1_11_91 (join z_2_1_1_1_11_187 z_2_1_1_1_11_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_91 : safe 1018802135 1011916800 2 91 48 :=
  scan_sound 1018802135 1011916800 2 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(155,0),(3225737204563,0),(3,0),(5,0),(4051555523947,0),(3,0),(7,0),(95,0),(3,0),(4479579654067,0),(13,0),(3,0),(1817023373707,0),(5,0),(3,0),(3679218468043,0),(4617952138843,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_187 : safe 1018802135 1011916800 2 187 48 :=
  scan_sound 1018802135 1011916800 2 187 [(11,0),(3,0),(26195,0),(5381434633987,0),(3,0),(95,0),(7786899629683,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(4820523707587,0),(3,0),(3031967183467,0),(832211487163,0),(3,0),(10160334570067,0),(5,0),(3,0),(95,0),(2029764302563,0),(3,0),(5,0),(13,0),(3,0),(7736567996923,0),(11,0),(3,0),(4066936192387,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(13210876576483,0),(3,0),(5,0),(95,0),(3,0),(1903150719283,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_283 : safe 1018802135 1011916800 2 283 7 :=
  scan_sound 1018802135 1011916800 2 283 [(5606778144187,0),(3,0),(7,0),(17,0),(3,0),(14713790908987,0),(5,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1018802135 1011916800 2 := block (n:=103) (join z_2_1_1_1_12_91 (join z_2_1_1_1_12_187 z_2_1_1_1_12_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_91 : safe 1018802135 1011916800 3 91 48 :=
  scan_sound 1018802135 1011916800 3 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(474260138850287,0),(1235,0),(3,0),(5,0),(619793758970791,0),(3,0),(7,0),(504863143605529,0),(3,0),(672896367572501,0),(13,0),(3,0),(152100935932439,0),(5,0),(3,0),(430544621479817,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_187 : safe 1018802135 1011916800 3 187 48 :=
  scan_sound 1018802135 1011916800 3 187 [(11,0),(3,0),(1147447350228413,0),(1347030303653059,0),(3,0),(736719382823231,0),(542576042350837,0),(3,0),(7,0),(5,0),(3,0),(11,0),(29240443629673,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1375686078200989,0),(3,0),(95,0),(1495,0),(3,0),(5785,0),(5,0),(3,0),(845,0),(1638298639521043,0),(3,0),(5,0),(13,0),(3,0),(907392508924673,0),(11,0),(3,0),(3024825915701891,0),(7,0),(3,0),(1133519881973429,0),(5,0),(3,0),(949393486030007,0),(450554845075693,0),(3,0),(5,0),(2681422785760111,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_283 : safe 1018802135 1011916800 3 283 7 :=
  scan_sound 1018802135 1011916800 3 283 [(94723752212449,0),(3,0),(7,0),(17,0),(3,0),(495077263880159,0),(5,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1018802135 1011916800 3 := block (n:=103) (join z_2_1_1_1_13_91 (join z_2_1_1_1_13_187 z_2_1_1_1_13_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_91 : safe 1018802135 1011916800 4 91 48 :=
  scan_sound 1018802135 1011916800 4 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(96491474843820403,0),(96640894293206563,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(110953850871697123,0),(13,0),(3,0),(119035472775948883,0),(5,0),(3,0),(113464268670139603,0),(86679484381922803,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_187 : safe 1018802135 1011916800 4 187 7 :=
  scan_sound 1018802135 1011916800 4 187 [(11,0),(3,0),(72035746920983683,0),(11797438583716483,0),(3,0),(2137674532966963,0),(135105617638749283,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1018802135 1011916800 4 := block (n:=55) (join z_2_1_1_1_14_91 z_2_1_1_1_14_187) (by decide)
private lemma b_2_1_1_1_15 : barrier 1018802135 1011916800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_16 : barrier 1018802135 1011916800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1018802135 1011916800 [] := by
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_91 : safe 90673390015 90071838720 1 91 48 :=
  scan_sound 90673390015 90071838720 1 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(95,0),(3,0),(5,0),(2163786998711,0),(3,0),(7,0),(2128124399753,0),(3,0),(2408097948493,0),(13,0),(3,0),(388400020615,0),(5,0),(3,0),(781761008473,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_187 : safe 90673390015 90071838720 1 187 48 :=
  scan_sound 90673390015 90071838720 1 187 [(11,0),(3,0),(2664615337093,0),(277960616699,0),(3,0),(1172852246527,0),(2631363082733,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2919521001209,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2070277257509,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(2281416296053,0),(1749709261547,0),(3,0),(5,0),(13,0),(3,0),(565262040769,0),(11,0),(3,0),(527251696699,0),(7,0),(3,0),(955376475949,0),(5,0),(3,0),(2575450433383,0),(2621454679829,0),(3,0),(5,0),(3319844969231,0),(3,0),(3100521329011,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_283 : safe 90673390015 90071838720 1 283 9 :=
  scan_sound 90673390015 90071838720 1 283 [(4545220940897,0),(3,0),(7,0),(17,0),(3,0),(5189120305375,0),(5,0),(3,0),(13,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 90673390015 90071838720 1 := block (n:=105) (join z_2_1_1_1_21_91 (join z_2_1_1_1_21_187 z_2_1_1_1_21_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_91 : safe 90673390015 90071838720 2 91 48 :=
  scan_sound 90673390015 90071838720 2 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(362086464883595,0),(3,0),(5,0),(365174883996515,0),(3,0),(7,0),(95,0),(3,0),(265735944443627,0),(13,0),(3,0),(94451783427203,0),(5,0),(3,0),(331250045483459,0),(513226639341011,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_187 : safe 90673390015 90071838720 2 187 48 :=
  scan_sound 90673390015 90071838720 2 187 [(11,0),(3,0),(26195,0),(361338015338171,0),(3,0),(95,0),(646325557416875,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(220069811184251,0),(3,0),(573626973950051,0),(291256970627123,0),(3,0),(698933046248075,0),(5,0),(3,0),(95,0),(182221244463515,0),(3,0),(5,0),(13,0),(3,0),(48789609654899,0),(11,0),(3,0),(278943741477179,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(1015062992430491,0),(3,0),(5,0),(95,0),(3,0),(176433494277227,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_283 : safe 90673390015 90071838720 2 283 9 :=
  scan_sound 90673390015 90071838720 2 283 [(710256443442227,0),(3,0),(7,0),(17,0),(3,0),(328142655691955,0),(5,0),(3,0),(13,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 90673390015 90071838720 2 := block (n:=105) (join z_2_1_1_1_22_91 (join z_2_1_1_1_22_187 z_2_1_1_1_22_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_91 : safe 90673390015 90071838720 3 91 48 :=
  scan_sound 90673390015 90071838720 3 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(1235,0),(3,0),(5,0),(67856485228446719,0),(3,0),(7,0),(6027678776509121,0),(3,0),(42818871741025309,0),(13,0),(3,0),(72734876610551791,0),(5,0),(3,0),(89019712601422513,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_187 : safe 90673390015 90071838720 3 187 30 :=
  scan_sound 90673390015 90071838720 3 187 [(11,0),(3,0),(101483191747122181,0),(80344549755396731,0),(3,0),(67788961210784599,0),(109174683567335933,0),(3,0),(7,0),(5,0),(3,0),(11,0),(35196706628333201,0),(3,0),(5,0),(7,0),(3,0),(13,0),(48409932835255781,0),(3,0),(95,0),(1495,0),(3,0),(5785,0),(5,0),(3,0),(845,0),(48263424786969419,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 90673390015 90071838720 3 := block (n:=78) (join z_2_1_1_1_23_91 z_2_1_1_1_23_187) (by decide)
private lemma b_2_1_1_1_24 : barrier 90673390015 90071838720 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_25 : barrier 90673390015 90071838720 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 90673390015 90071838720 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 90673390015 90071838720 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_1_1_1_21
  · exact b_2_1_1_1_22
  · exact b_2_1_1_1_23
  · exact b_2_1_1_1_24
  · exact b_2_1_1_1_25
  · exact b_2_1_1_1_26

private lemma row_2_1_1_1 : certified 11447215 11243520 [89] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 1374652346803 (by decide)) (takeCase (fun _ => quick 33817274491115 (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_91 : safe 31582866185 31401043200 1 91 48 :=
  scan_sound 31582866185 31401043200 1 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(1015258446641,0),(5,0),(3,0),(25934024687,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_187 : safe 31582866185 31401043200 1 187 48 :=
  scan_sound 31582866185 31401043200 1 187 [(11,0),(3,0),(1102659230243,0),(1087197757021,0),(3,0),(206614966649,0),(1158814559227,0),(3,0),(7,0),(5,0),(3,0),(11,0),(990998402383,0),(3,0),(5,0),(7,0),(3,0),(13,0),(610987635331,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(260646467507,0),(82898173933,0),(3,0),(5,0),(13,0),(3,0),(621995310023,0),(11,0),(3,0),(1032084545309,0),(7,0),(3,0),(1477047230651,0),(5,0),(3,0),(141227131217,0),(1173522514963,0),(3,0),(5,0),(285742186729,0),(3,0),(174754688933,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_283 : safe 31582866185 31401043200 1 283 32 :=
  scan_sound 31582866185 31401043200 1 283 [(294419237671,0),(3,0),(7,0),(17,0),(3,0),(624659510681,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(990824174959,0),(3,0),(65,0),(993099178501,0),(3,0),(640723482209,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 31582866185 31401043200 1 := block (n:=128) (join z_2_1_1_2_11_91 (join z_2_1_1_2_11_187 z_2_1_1_2_11_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_91 : safe 31582866185 31401043200 2 91 48 :=
  scan_sound 31582866185 31401043200 2 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(56500305049813,0),(170194003834693,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_187 : safe 31582866185 31401043200 2 187 48 :=
  scan_sound 31582866185 31401043200 2 187 [(11,0),(3,0),(26195,0),(129424658488477,0),(3,0),(95,0),(177389432578093,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(134628192986077,0),(3,0),(208758737540917,0),(229866613227493,0),(3,0),(27491428194637,0),(5,0),(3,0),(95,0),(336813275425213,0),(3,0),(5,0),(13,0),(3,0),(89007346367653,0),(11,0),(3,0),(219455056963357,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(164843098542013,0),(3,0),(5,0),(95,0),(3,0),(474605442664813,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_283 : safe 31582866185 31401043200 2 283 32 :=
  scan_sound 31582866185 31401043200 2 283 [(100745728474597,0),(3,0),(7,0),(17,0),(3,0),(367869682731877,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(332427619850197,0),(3,0),(95,0),(355200557427757,0),(3,0),(578019725338357,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(675656466135037,0),(3,0),(11,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 31582866185 31401043200 2 := block (n:=128) (join z_2_1_1_2_12_91 (join z_2_1_1_2_12_187 z_2_1_1_2_12_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_91 : safe 31582866185 31401043200 3 91 48 :=
  scan_sound 31582866185 31401043200 3 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(32779484354712407,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_187 : safe 31582866185 31401043200 3 187 48 :=
  scan_sound 31582866185 31401043200 3 187 [(11,0),(3,0),(34276703416245923,0),(37390873486151389,0),(3,0),(6821453278501601,0),(32545252173010027,0),(3,0),(7,0),(5,0),(3,0),(11,0),(35725297844002423,0),(3,0),(5,0),(7,0),(3,0),(13,0),(12239334034734019,0),(3,0),(95,0),(1495,0),(3,0),(5785,0),(5,0),(3,0),(845,0),(20467362615304333,0),(3,0),(5,0),(13,0),(3,0),(36585218885908703,0),(11,0),(3,0),(53887645636684061,0),(7,0),(3,0),(10024636740966059,0),(5,0),(3,0),(88587620474043497,0),(118854918621074803,0),(3,0),(5,0),(20074508024303281,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_283 : safe 31582866185 31401043200 3 283 19 :=
  scan_sound 31582866185 31401043200 3 283 [(119401742231214079,0),(3,0),(7,0),(17,0),(3,0),(108749231200487489,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(117986005190677909,0),(3,0),(65,0),(11,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 31582866185 31401043200 3 := block (n:=115) (join z_2_1_1_2_13_91 (join z_2_1_1_2_13_187 z_2_1_1_2_13_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_91 : safe 31582866185 31401043200 4 91 6 :=
  scan_sound 31582866185 31401043200 4 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 31582866185 31401043200 4 := block (n:=6) z_2_1_1_2_14_91 (by decide)
private lemma b_2_1_1_2_15 : barrier 31582866185 31401043200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 31582866185 31401043200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 31582866185 31401043200 [] := by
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

private lemma row_2_1_1_2 : certified 354863665 348900480 [89] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 46548809573 (by decide)) (takeCase (fun _ => quick 2109860851693 (by decide)) (takeCase (fun _ => quick 2701163164360757 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [89] := branch (takeCase (fun _ => quick 172616339293 (by decide)) (takeCase (fun _ => quick 178576883597477 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [89] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 327724046764465 322227736456320 [89] := branch (takeCase (fun _ => quick 2630769478907293 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 89] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_91 : safe 23432449105 23316249600 1 91 48 :=
  scan_sound 23432449105 23316249600 1 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_187 : safe 23432449105 23316249600 1 187 48 :=
  scan_sound 23432449105 23316249600 1 187 [(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(58873012631,0),(3,0),(5,0),(7,0),(3,0),(13,0),(790449124907,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(389758946779,0),(952344989381,0),(3,0),(5,0),(13,0),(3,0),(277265536591,0),(11,0),(3,0),(862063469173,0),(7,0),(3,0),(1038465890467,0),(5,0),(3,0),(1094665008649,0),(969815768891,0),(3,0),(5,0),(643357641953,0),(3,0),(928830625981,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_283 : safe 23432449105 23316249600 1 283 48 :=
  scan_sound 23432449105 23316249600 1 283 [(517272259247,0),(3,0),(7,0),(17,0),(3,0),(749555379217,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(550777687223,0),(3,0),(65,0),(1204635921437,0),(3,0),(912406059673,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(372776135231,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(145727925103,0),(942615864569,0),(3,0),(302092087957,0),(5,0),(3,0),(1057555608259,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(1385996033537,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_379 : safe 23432449105 23316249600 1 379 12 :=
  scan_sound 23432449105 23316249600 1 379 [(95,0),(3,0),(1095314022667,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(871967260553,0),(3,0),(951464064421,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 23432449105 23316249600 1 := block (n:=156) (join (join z_2_1_2_1_11_91 z_2_1_2_1_11_187) (join z_2_1_2_1_11_283 z_2_1_2_1_11_379)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_91 : safe 23432449105 23316249600 2 91 48 :=
  scan_sound 23432449105 23316249600 2 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_187 : safe 23432449105 23316249600 2 187 48 :=
  scan_sound 23432449105 23316249600 2 187 [(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(43706749142069,0),(3,0),(20739767670989,0),(233198552251901,0),(3,0),(204161097932069,0),(5,0),(3,0),(95,0),(190827659989781,0),(3,0),(5,0),(13,0),(3,0),(57107597580221,0),(11,0),(3,0),(283929771222389,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(158432538909461,0),(3,0),(5,0),(95,0),(3,0),(136720781910341,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_283 : safe 23432449105 23316249600 2 283 48 :=
  scan_sound 23432449105 23316249600 2 283 [(91711442872829,0),(3,0),(7,0),(17,0),(3,0),(137173773483389,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(319011470487149,0),(3,0),(95,0),(287920794975749,0),(3,0),(299566390182029,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(511075833778781,0),(3,0),(5,0),(276723613337429,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(400569268470341,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_379 : safe 23432449105 23316249600 2 379 12 :=
  scan_sound 23432449105 23316249600 2 379 [(578963647219901,0),(3,0),(631375084186229,0),(5,0),(3,0),(365390946294461,0),(17,0),(3,0),(5,0),(155,0),(3,0),(192872249673941,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 23432449105 23316249600 2 := block (n:=156) (join (join z_2_1_2_1_12_91 z_2_1_2_1_12_187) (join z_2_1_2_1_12_283 z_2_1_2_1_12_379)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_91 : safe 23432449105 23316249600 3 91 48 :=
  scan_sound 23432449105 23316249600 3 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_187 : safe 23432449105 23316249600 3 187 48 :=
  scan_sound 23432449105 23316249600 3 187 [(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(43202889115919231,0),(3,0),(5,0),(7,0),(3,0),(13,0),(9771932711060843,0),(3,0),(95,0),(1495,0),(3,0),(5785,0),(5,0),(3,0),(845,0),(20360110090183781,0),(3,0),(5,0),(13,0),(3,0),(70740178601237671,0),(11,0),(3,0),(23567073123942517,0),(7,0),(3,0),(40173050897013523,0),(5,0),(3,0),(2039824458765409,0),(53770522838543771,0),(3,0),(5,0),(42622097050967657,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_283 : safe 23432449105 23316249600 3 283 32 :=
  scan_sound 23432449105 23316249600 3 283 [(28224488987544263,0),(3,0),(7,0),(17,0),(3,0),(54138151858643833,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(90568635075753773,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(95068613792560631,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 23432449105 23316249600 3 := block (n:=128) (join z_2_1_2_1_13_91 (join z_2_1_2_1_13_187 z_2_1_2_1_13_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_91 : safe 23432449105 23316249600 4 91 9 :=
  scan_sound 23432449105 23316249600 4 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 23432449105 23316249600 4 := block (n:=9) z_2_1_2_1_14_91 (by decide)
private lemma b_2_1_2_1_15 : barrier 23432449105 23316249600 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 23432449105 23316249600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 23432449105 23316249600 [] := by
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

private lemma row_2_1_2_1 : certified 263285945 259069440 [89] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 237204935293 (by decide)) (takeCase (fun _ => quick 30478538655941 (by decide)) (takeCase (fun _ => quick 330282337674829 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [89] := branch (takeCase (fun _ => quick 56900348171 (by decide)) (takeCase (fun _ => quick 1665883856755 (by decide)) (takeCase (fun _ => quick 705269602116251 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [89] := branch (takeCase (fun _ => quick 62702176925291 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [89] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 89] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [89] := branch (takeCase (fun _ => quick 19947198547 (by decide)) (takeCase (fun _ => quick 4510674356363 (by decide)) (takeCase (fun _ => quick 842725268370307 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [89] := branch (takeCase (fun _ => quick 3326126447437 (by decide)) (takeCase (fun _ => quick 210683888721173 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [89] := branch (takeCase (fun _ => quick 1713370093759117 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 89] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [89] := branch (takeCase (fun _ => quick 664439410469 (by decide)) (takeCase (fun _ => quick 124584836027821 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [89] := branch (takeCase (fun _ => quick 52217692272059 (by decide)) (takeCase (fun _ => quick 1006146496134787 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 89] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [89] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [89] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 89] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [89] := branch (takeCase (fun _ => quick 1036439744630741 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 89] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [31, 89] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 89] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_91 : safe 19357240565 19277015040 1 91 48 :=
  scan_sound 19357240565 19277015040 1 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_187 : safe 19357240565 19277015040 1 187 48 :=
  scan_sound 19357240565 19277015040 1 187 [(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(690545191393,0),(3,0),(5,0),(13,0),(3,0),(512595912611,0),(11,0),(3,0),(973358107601,0),(7,0),(3,0),(530546808167,0),(5,0),(3,0),(785036837333,0),(870207955999,0),(3,0),(5,0),(783687316429,0),(3,0),(933607893113,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_283 : safe 19357240565 19277015040 1 283 48 :=
  scan_sound 19357240565 19277015040 1 283 [(303797003395,0),(3,0),(7,0),(17,0),(3,0),(459013458749,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(882193535467,0),(3,0),(65,0),(1174059610201,0),(3,0),(431048133413,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(908008645843,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(973958768195,0),(93057248773,0),(3,0),(705306743153,0),(5,0),(3,0),(1138189686023,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(722911397485,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_379 : safe 19357240565 19277015040 1 379 48 :=
  scan_sound 19357240565 19277015040 1 379 [(95,0),(3,0),(1409927498159,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(1338201230677,0),(3,0),(1282837350209,0),(13,0),(3,0),(11,0),(81856686073,0),(3,0),(7,0),(5,0),(3,0),(1364423972603,0),(214398480061,0),(3,0),(5,0),(7,0),(3,0),(1003440261503,0),(155,0),(3,0),(19,0),(1047402845623,0),(3,0),(835689127139,0),(5,0),(3,0),(1138792947473,0),(11,0),(3,0),(5,0),(1362127865545,0),(3,0),(1225012552469,0),(557041262431,0),(3,0),(65,0),(7,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_475 : safe 19357240565 19277015040 1 475 4 :=
  scan_sound 19357240565 19277015040 1 475 [(5,0),(3,0),(1355296962383,0),(13,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 19357240565 19277015040 1 := block (n:=196) (join (join z_2_2_1_1_11_91 z_2_2_1_1_11_187) (join z_2_2_1_1_11_283 (join z_2_2_1_1_11_379 z_2_2_1_1_11_475))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_91 : safe 19357240565 19277015040 2 91 48 :=
  scan_sound 19357240565 19277015040 2 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_187 : safe 19357240565 19277015040 2 187 48 :=
  scan_sound 19357240565 19277015040 2 187 [(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(210888408785785,0),(11,0),(3,0),(208744982250193,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(229102098488305,0),(3,0),(5,0),(95,0),(3,0),(235260041436769,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_283 : safe 19357240565 19277015040 2 283 48 :=
  scan_sound 19357240565 19277015040 2 283 [(285166883360953,0),(3,0),(7,0),(17,0),(3,0),(36192774128185,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(147365117148265,0),(3,0),(95,0),(357434234552353,0),(3,0),(18748712980489,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(354545126286745,0),(3,0),(5,0),(279239753386801,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(138708199017313,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_379 : safe 19357240565 19277015040 2 379 48 :=
  scan_sound 19357240565 19277015040 2 379 [(386901970913401,0),(3,0),(395978806474705,0),(5,0),(3,0),(453223278568057,0),(17,0),(3,0),(5,0),(155,0),(3,0),(53010250521265,0),(13,0),(3,0),(11,0),(554103348817249,0),(3,0),(7,0),(5,0),(3,0),(65,0),(617077733692729,0),(3,0),(5,0),(7,0),(3,0),(65196548974897,0),(264239183853169,0),(3,0),(19,0),(155,0),(3,0),(252704137343737,0),(5,0),(3,0),(93620660017489,0),(11,0),(3,0),(5,0),(281148391310593,0),(3,0),(719737344521833,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_475 : safe 19357240565 19277015040 2 475 4 :=
  scan_sound 19357240565 19277015040 2 475 [(5,0),(3,0),(758099753711761,0),(13,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 19357240565 19277015040 2 := block (n:=196) (join (join z_2_2_1_1_12_91 z_2_2_1_1_12_187) (join z_2_2_1_1_12_283 (join z_2_2_1_1_12_379 z_2_2_1_1_12_475))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_91 : safe 19357240565 19277015040 3 91 48 :=
  scan_sound 19357240565 19277015040 3 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_187 : safe 19357240565 19277015040 3 187 48 :=
  scan_sound 19357240565 19277015040 3 187 [(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(55423692581341979,0),(11,0),(3,0),(15415579578804689,0),(7,0),(3,0),(1479585111260951,0),(5,0),(3,0),(32785865368601933,0),(48154970064331519,0),(3,0),(5,0),(47242167577594549,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_283 : safe 19357240565 19277015040 3 283 40 :=
  scan_sound 19357240565 19277015040 3 283 [(70096632975650491,0),(3,0),(7,0),(17,0),(3,0),(71432417750614661,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(38082311728924201,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(132792898165092907,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(36536405065967099,0),(23316058261972573,0),(3,0),(66840635964061361,0),(5,0),(3,0),(65,0),(19,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 19357240565 19277015040 3 := block (n:=136) (join z_2_2_1_1_13_91 (join z_2_2_1_1_13_187 z_2_2_1_1_13_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_91 : safe 19357240565 19277015040 4 91 11 :=
  scan_sound 19357240565 19277015040 4 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 19357240565 19277015040 4 := block (n:=11) z_2_2_1_1_14_91 (by decide)
private lemma b_2_2_1_1_15 : barrier 19357240565 19277015040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 19357240565 19277015040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 19357240565 19277015040 [] := by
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

private lemma row_2_2_1_1 : certified 217497085 214189056 [89] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 1534045204793 (by decide)) (takeCase (fun _ => quick 29994636164065 (by decide)) (takeCase (fun _ => quick 2159057733747401 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [89] := branch (takeCase (fun _ => quick 26914904527 (by decide)) (takeCase (fun _ => quick 8314021443047 (by decide)) (takeCase (fun _ => quick 333579117199999 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [89] := branch (takeCase (fun _ => quick 111331978625167 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [89] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 89] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [89] := branch (takeCase (fun _ => quick 17720737367 (by decide)) (takeCase (fun _ => quick 5419461393967 (by decide)) (takeCase (fun _ => quick 574695336985799 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [89] := branch (takeCase (fun _ => quick 672833407553 (by decide)) (takeCase (fun _ => quick 884604075723253 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [89] := branch (takeCase (fun _ => quick 846122872175969 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 89] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [89] := branch (takeCase (fun _ => quick 294612242113 (by decide)) (takeCase (fun _ => quick 153451497825449 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [89] := branch (takeCase (fun _ => quick 35562382286623 (by decide)) (takeCase (fun _ => quick 262921886971895 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 89] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [89] := branch (takeCase (fun _ => quick 2742245978087 (by decide)) (takeCase (fun _ => quick 4678748670640831 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [89] := branch (takeCase (fun _ => quick 1005229038711353 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 89] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [89] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 89] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 89] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 89] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [89] := branch (takeCase (fun _ => quick 22396163083 (by decide)) (takeCase (fun _ => quick 712190216963 (by decide)) (takeCase (fun _ => quick 451307417688763 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [89] := branch (takeCase (fun _ => quick 1300841322133 (by decide)) (takeCase (fun _ => quick 194751824357021 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [89] := branch (takeCase (fun _ => quick 1136543765190613 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 89] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [89] := branch (takeCase (fun _ => quick 1557807743021 (by decide)) (takeCase (fun _ => quick 27167194828789 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [89] := branch (takeCase (fun _ => quick 22502615611571 (by decide)) (takeCase (fun _ => quick 2238104677115179 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 89] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [89] := branch (takeCase (fun _ => quick 28699938625627 (by decide)) (takeCase (fun _ => quick 651233884940243 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [89] := branch (takeCase (fun _ => quick 157260592949317 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 89] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [89] := branch (takeCase (fun _ => quick 561186595874909 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 89] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 89] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 89] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [89] := branch (takeCase (fun _ => quick 1217483565865 (by decide)) (takeCase (fun _ => quick 473890731269969 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [89] := branch (takeCase (fun _ => quick 40276856602615 (by decide)) (takeCase (fun _ => quick 7959738654364847 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 89] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [89] := branch (takeCase (fun _ => quick 12913830142655 (by decide)) (takeCase (fun _ => quick 13878965901512407 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [89] := branch (takeCase (fun _ => quick 220311457856873 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 89] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [89] := branch (takeCase (fun _ => quick 732301066121113 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 89] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 89] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 89] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [89] := branch (takeCase (fun _ => quick 23241331500883 (by decide)) (takeCase (fun _ => quick 1532172004401035 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [89] := branch (takeCase (fun _ => quick 663257742661453 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 89] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [89] := branch (takeCase (fun _ => quick 482537756406821 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 89] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 89] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 89] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [89] := branch (takeCase (fun _ => quick 267129011608513 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 89] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 89] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 89] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 89] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 89] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 89] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 89] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 89] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 89] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 89] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_91 : safe 13244427755 13160448000 1 91 48 :=
  scan_sound 13244427755 13160448000 1 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(289062231643,0),(3,0),(7,0),(420877698277,0),(3,0),(360613721753,0),(13,0),(3,0),(226513476587,0),(5,0),(3,0),(183100900469,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_187 : safe 13244427755 13160448000 1 187 48 :=
  scan_sound 13244427755 13160448000 1 187 [(11,0),(3,0),(441972037361,0),(211414168207,0),(3,0),(360691230083,0),(421029937849,0),(3,0),(7,0),(5,0),(3,0),(11,0),(140013531541,0),(3,0),(5,0),(7,0),(3,0),(13,0),(523208741137,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(440430162209,0),(489220344511,0),(3,0),(5,0),(13,0),(3,0),(423148848701,0),(11,0),(3,0),(240719515343,0),(7,0),(3,0),(144675926777,0),(5,0),(3,0),(206380354379,0),(569775593281,0),(3,0),(5,0),(341963617363,0),(3,0),(55771327271,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_283 : safe 13244427755 13160448000 1 283 16 :=
  scan_sound 13244427755 13160448000 1 283 [(665594139997,0),(3,0),(7,0),(17,0),(3,0),(48959623907,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(80935528693,0),(3,0),(65,0),(101550784327,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 13244427755 13160448000 1 := block (n:=112) (join z_3_1_1_1_11_91 (join z_3_1_1_1_11_187 z_3_1_1_1_11_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_91 : safe 13244427755 13160448000 2 91 48 :=
  scan_sound 13244427755 13160448000 2 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(95,0),(3,0),(52830987335359,0),(13,0),(3,0),(43557021526519,0),(5,0),(3,0),(73346111187511,0),(6321720528391,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_187 : safe 13244427755 13160448000 2 187 48 :=
  scan_sound 13244427755 13160448000 2 187 [(11,0),(3,0),(26195,0),(72385918744399,0),(3,0),(95,0),(71039290957951,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(32034133064719,0),(3,0),(42356803896919,0),(60168964257511,0),(3,0),(40044888404959,0),(5,0),(3,0),(95,0),(65778025514671,0),(3,0),(5,0),(13,0),(3,0),(166350870618151,0),(11,0),(3,0),(162090626613199,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(110761870312111,0),(3,0),(5,0),(95,0),(3,0),(56031466198591,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_283 : safe 13244427755 13160448000 2 283 16 :=
  scan_sound 13244427755 13160448000 2 283 [(143592623907559,0),(3,0),(7,0),(17,0),(3,0),(67965481687399,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(10303505497399,0),(3,0),(95,0),(173672407729279,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 13244427755 13160448000 2 := block (n:=112) (join z_3_1_1_1_12_91 (join z_3_1_1_1_12_187 z_3_1_1_1_12_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_91 : safe 13244427755 13160448000 3 91 48 :=
  scan_sound 13244427755 13160448000 3 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(10290753744271933,0),(3,0),(8255762732123177,0),(13,0),(3,0),(8328320305108403,0),(5,0),(3,0),(1060050869824109,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_187 : safe 13244427755 13160448000 3 187 48 :=
  scan_sound 13244427755 13160448000 3 187 [(11,0),(3,0),(16867109021626481,0),(9378560883862543,0),(3,0),(2272114644510587,0),(12080423318477449,0),(3,0),(7,0),(5,0),(3,0),(11,0),(11620999534051021,0),(3,0),(5,0),(7,0),(3,0),(13,0),(29224187821996753,0),(3,0),(95,0),(1495,0),(3,0),(5785,0),(5,0),(3,0),(10985,0),(18524896836796831,0),(3,0),(5,0),(13,0),(3,0),(6968799115701701,0),(11,0),(3,0),(8039219024998607,0),(7,0),(3,0),(41515054684706633,0),(5,0),(3,0),(47813257734128339,0),(47095941269382241,0),(3,0),(5,0),(16251305522224747,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_283 : safe 13244427755 13160448000 3 283 16 :=
  scan_sound 13244427755 13160448000 3 283 [(16195348245351973,0),(3,0),(7,0),(17,0),(3,0),(33121796996057243,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(1663193676548983,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 13244427755 13160448000 3 := block (n:=112) (join z_3_1_1_1_13_91 (join z_3_1_1_1_13_187 z_3_1_1_1_13_283)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_91 : safe 13244427755 13160448000 4 91 15 :=
  scan_sound 13244427755 13160448000 4 91 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 13244427755 13160448000 4 := block (n:=15) z_3_1_1_1_14_91 (by decide)
private lemma b_3_1_1_1_15 : barrier 13244427755 13160448000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 13244427755 13160448000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 13244427755 13160448000 [] := by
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

private lemma row_3_1_1_1 : certified 148813795 146227200 [89] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 203996678759 (by decide)) (takeCase (fun _ => quick 16903463536831 (by decide)) (takeCase (fun _ => quick 985310820232919 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [89] := branch (takeCase (fun _ => quick 37511050321 (by decide)) (takeCase (fun _ => quick 6129879827129 (by decide)) (takeCase (fun _ => quick 19862258191201 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [89] := branch (takeCase (fun _ => quick 70368894575761 (by decide)) (takeCase (fun _ => quick 1072379380813049 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [89] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 89] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [89] := branch (takeCase (fun _ => quick 43360656137 (by decide)) (takeCase (fun _ => quick 2748987861553 (by decide)) (takeCase (fun _ => quick 331222287244697 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [89] := branch (takeCase (fun _ => quick 576329440727 (by decide)) (takeCase (fun _ => quick 3598674660463 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [89] := branch (takeCase (fun _ => quick 373916447693207 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 89] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [89] := branch (takeCase (fun _ => quick 205104497119 (by decide)) (takeCase (fun _ => quick 5640503348471 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [89] := branch (takeCase (fun _ => quick 6111180291649 (by decide)) (takeCase (fun _ => quick 2888162953574441 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 89] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [89] := branch (takeCase (fun _ => quick 26400655896953 (by decide)) (takeCase (fun _ => quick 1227560671870497 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [89] := branch (takeCase (fun _ => quick 98239520940263 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 89] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [89] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 89] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 89] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 89] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [89] := branch (takeCase (fun _ => quick 4323130069 (by decide)) (takeCase (fun _ => quick 3753134784221 (by decide)) (takeCase (fun _ => quick 159140912374309 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [89] := branch (takeCase (fun _ => quick 1034758821259 (by decide)) (takeCase (fun _ => quick 102296230533251 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [89] := branch (takeCase (fun _ => quick 705814110175819 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 89] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [89] := branch (takeCase (fun _ => quick 188853712883 (by decide)) (takeCase (fun _ => quick 79755726083371 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [89] := branch (takeCase (fun _ => quick 12887193294893 (by decide)) (takeCase (fun _ => quick 3189618780960517 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 89] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [89] := branch (takeCase (fun _ => quick 6464540141701 (by decide)) (takeCase (fun _ => quick 1517472463676429 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [89] := branch (takeCase (fun _ => quick 372149873777371 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 89] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [89] := branch (takeCase (fun _ => quick 188497362620867 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 89] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 89] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 89] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [89] := branch (takeCase (fun _ => quick 814111196791 (by decide)) (takeCase (fun _ => quick 41265266287439 (by decide)) (takeCase (fun _ => quick 1334306267319271 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [89] := branch (takeCase (fun _ => quick 23986905595561 (by decide)) (takeCase (fun _ => quick 227123990592209 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 89] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [89] := branch (takeCase (fun _ => quick 10302338451617 (by decide)) (takeCase (fun _ => quick 230415771320713 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [89] := branch (takeCase (fun _ => quick 80691922348607 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 89] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [89] := branch (takeCase (fun _ => quick 29481211164679 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 89] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 89] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 89] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [89] := branch (takeCase (fun _ => quick 14834020922509 (by decide)) (takeCase (fun _ => quick 83847999536981 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [89] := branch (takeCase (fun _ => quick 463070416904659 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 89] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [89] := branch (takeCase (fun _ => quick 180467927281403 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 89] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 89] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 89] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [89] := branch (takeCase (fun _ => quick 163622379384031 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 89] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 446051939298485 440312636467200 [89] := branch (takeCase (fun _ => quick 893209011621497 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 89] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 89] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 89] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 368477688985705 363078781685760 [89] := branch (takeCase (fun _ => quick 1190544529387909 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 89] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 89] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 89] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 89] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 89] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 89] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 89] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 89] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [89] := branch (takeCase (fun _ => quick 11447337547 (by decide)) (takeCase (fun _ => quick 1560823522115 (by decide)) (takeCase (fun _ => quick 157129877236987 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [89] := branch (takeCase (fun _ => quick 526199227477 (by decide)) (takeCase (fun _ => quick 93021130069085 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [89] := branch (takeCase (fun _ => quick 343772970050197 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 89] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [89] := branch (takeCase (fun _ => quick 137432782829 (by decide)) (takeCase (fun _ => quick 55256547731893 (by decide)) (takeCase (fun _ => quick 2105224164900029 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [89] := branch (takeCase (fun _ => quick 16656380786579 (by decide)) (takeCase (fun _ => quick 860502573836107 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 89] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [89] := branch (takeCase (fun _ => quick 4896274539163 (by decide)) (takeCase (fun _ => quick 188428388850707 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [89] := branch (takeCase (fun _ => quick 323766546464773 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 89] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [89] := branch (takeCase (fun _ => quick 256556081098781 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 89] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 89] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 89] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [89] := branch (takeCase (fun _ => quick 127120045033 (by decide)) (takeCase (fun _ => quick 231603503583761 (by decide)) (takeCase (fun _ => quick 2051335600917625 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [89] := branch (takeCase (fun _ => quick 5708515762231 (by decide)) (takeCase (fun _ => quick 3556676698043087 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 89] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [89] := branch (takeCase (fun _ => quick 5868706766591 (by decide)) (takeCase (fun _ => quick 19529925692695 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [89] := branch (takeCase (fun _ => quick 449514349134017 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 89] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [89] := branch (takeCase (fun _ => quick 28224831607897 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 89] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 447222508609955 441454271011968 [89] := branch (takeCase (fun _ => quick 1106802049675535 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 89] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 89] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 89] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [89] := branch (takeCase (fun _ => quick 6852595874707 (by decide)) (takeCase (fun _ => quick 809750067535307 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [89] := branch (takeCase (fun _ => quick 37556910211597 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 89] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [89] := branch (takeCase (fun _ => quick 161867686785509 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 89] := branch (takeCase row_4_3_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 369444681025615 364728745574400 [89] := branch (takeCase (fun _ => quick 2002424111267683 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 89] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 89] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 89] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [89] := branch (takeCase (fun _ => quick 186331291274881 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 411347669421715 405742173762528 [89] := branch (takeCase (fun _ => quick 2355527155056415 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 89] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [89] := branch (takeCase (fun _ => quick 4525040899531559 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 89] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 89] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 89] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [89] := branch (takeCase (fun _ => quick 3021806886394267 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 89] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 89] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 89] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 89] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 89] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 89] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 89] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 89] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (capEnd (by decide))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [89] := branch (takeCase (fun _ => quick 31471672759 (by decide)) (takeCase (fun _ => quick 31992303406223 (by decide)) (takeCase (fun _ => quick 1850521833690919 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [89] := branch (takeCase (fun _ => quick 12704027893609 (by decide)) (takeCase (fun _ => quick 750114928652945 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 89] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [89] := branch (takeCase (fun _ => quick 7397616345953 (by decide)) (takeCase (fun _ => quick 756719702635081 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [89] := branch (takeCase (fun _ => quick 145668333680063 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 89] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [89] := branch (takeCase (fun _ => quick 167511654030151 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 412427164690645 406448125171200 [89] := branch (takeCase (fun _ => quick 769023810012121 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 89] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [89] := branch (takeCase (fun _ => quick 3417224220425297 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 89] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 89] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 89] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [89] := branch (takeCase (fun _ => quick 6458840238157 (by decide)) (takeCase (fun _ => quick 1063470550890773 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [89] := branch (takeCase (fun _ => quick 166351742184595 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 89] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [89] := branch (takeCase (fun _ => quick 110736788279099 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 340700701266185 336618611779464 [89] := branch (takeCase (fun _ => quick 3062763148092677 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 89] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [89] := branch (takeCase (fun _ => quick 401550377567869 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 89] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 89] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 89] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [89] := branch (takeCase (fun _ => quick 12884388192799 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [89] := branch (takeCase (fun _ => quick 4532837813764609 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 89] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [89] := branch (takeCase (fun _ => quick 654021684390713 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 89] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 89] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 89] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [89] := branch (takeCase (fun _ => quick 1402956971700037 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 89] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 89] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 89] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 89] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 89] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 89] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 89] := branch (takeCase row_5_6_1 (capEnd (by decide)))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [31, 89] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 89] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 89] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [89] := branch (takeCase (fun _ => quick 4313112199123 (by decide)) (takeCase (fun _ => quick 431746881137675 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [89] := branch (takeCase (fun _ => quick 139943150162893 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 314193095218015 309064050647040 [89] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 89] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [89] := branch (takeCase (fun _ => quick 123922798543781 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [89] := branch (takeCase (fun _ => quick 1269716609938331 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 89] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [89] := branch (takeCase (fun _ => quick 1295761089617827 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 89] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 89] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 89] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [89] := branch (takeCase (fun _ => quick 23647764005185 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [89] := branch (takeCase (fun _ => quick 1750398567762655 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 89] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [89] := branch (takeCase (fun _ => quick 955386341639783 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 89] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 89] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 89] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [89] := branch (takeCase (fun _ => quick 1346210948019163 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 89] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 89] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 89] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 89] := branch (capEnd (by decide))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [31, 89] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 89] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 89] := branch (capEnd (by decide))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [31, 89] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 89] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 89] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 89] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 89] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [89] := branch (takeCase (fun _ => quick 38170323044191 (by decide)) (takeCase (fun _ => quick 567499946380919 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [89] := branch (takeCase (fun _ => quick 276099924154561 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 89] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [89] := branch (takeCase (fun _ => quick 1332659731175417 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 89] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 89] := branch (capEnd (by decide))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [31, 89] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 89] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [89] := branch (takeCase (fun _ => quick 1268556100369669 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 89] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 89] := branch (capEnd (by decide))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [31, 89] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 89] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 89] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 89] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 89] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 89] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 89] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 89] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 89] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [89] := branch (takeCase (fun _ => quick 362058901757467 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 89] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 89] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 89] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 89] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 89] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 89] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 89] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 89] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 89] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 89] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 89] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 89] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 89] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 89] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 89] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 89] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 89] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 89] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 89] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 89] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 89] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 89] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 89] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 89] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 89] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 89] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 89] := branch (takeCase row_12_1 (capEnd (by decide)))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 31, 89] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 89] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 89] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 89] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 89, 93, 95, 115, 155, 195, 247, 267, 285, 299, 345, 403, 437, 445, 465, 589, 713, 741, 897, 1157, 1209, 1235, 1311, 1335, 1495, 1691, 1767, 2015, 2047, 2139, 2185, 2759, 2945, 3471, 3565, 3705, 4485, 5073, 5681, 5785, 6045, 6141, 6555, 7657, 8277, 8455, 8835, 9269, 10235, 10695, 13547, 13795, 17043, 17355, 21983, 22971, 25365, 26611, 27807, 28405, 30705, 35867, 38285, 38893, 40641, 41385, 46345, 52421, 63457, 65949, 67735, 79833, 85215, 107601, 109915, 114855, 116679, 133055, 139035, 157263, 176111, 179335, 190371, 194465, 203205, 262105, 317285, 329745, 399165, 505609, 528333, 538005, 583395, 681473, 786315, 824941, 880555, 951855, 1205683, 1516827, 2044419, 2474823, 2528045, 2641665, 3407365, 3617049, 4124705, 6028415, 7584135, 10222095, 12374115, 15673879, 18085245, 47021637, 78369395]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 235108185 31 31 229378215 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 91 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*89^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*89^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 89 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 235108185 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 89))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 91^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 91^8 ≤ m := by
      rw [show 91^8=91^7*91 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 235108185*91^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 91 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 91) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=89) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*89^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (89^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 89)]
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
  have lim : 3*N*91^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 235108185 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*89^(h-1)*m
  have en : 3*N*m = 235108185*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 89) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (47021637*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 235108185*M = 47021637*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (47021637*M) := (show Odd 47021637 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 89 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (89, 1, false)] 91 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*89^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := caseK
