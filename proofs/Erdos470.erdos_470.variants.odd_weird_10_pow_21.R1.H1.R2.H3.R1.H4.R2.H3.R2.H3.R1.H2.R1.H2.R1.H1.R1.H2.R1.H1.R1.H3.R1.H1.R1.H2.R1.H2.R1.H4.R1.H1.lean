import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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

private def limit (N D : ℕ) := max 45 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*45*(3000000*45) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*45+1) ≤ N*u*(3000000*45) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*45+1) ≤ N*u^2*(3000000*45))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 45 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*45^3*(3000000*45)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*45 ≤ q := by omega
  have pp : 45 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*45 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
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
  have upper : D*geomSum p a*(3000000*45+1) ≤ N*p^a*(3000000*45) := by
    have t : D*(u+1)*(3000000*45+1) ≤ N*u*(3000000*45) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*45+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*45 ≤ q-3000000*45 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    45 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 45 n)
    (cap : 10^21 ≤ 3*(N*(45+2*n)^a)*(45+2*n) ∨
      D*(45+2*n)^2 ≤ N*(44+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 45+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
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

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*45^2≤N*44^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*45^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*45^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*45^2) :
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
private lemma z_1_1_1_1_11_45 : safe 50078015 49674240 1 45 48 :=
  scan_sound 50078015 49674240 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1020582085,42),(3,0),(732781673,39),(7,0),(3,0),(115,0),(248041873,34)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_141 : safe 50078015 49674240 1 141 48 :=
  scan_sound 50078015 49674240 1 141 [(3,0),(11,0),(5,0),(3,0),(197389583,30),(95,0),(3,0),(5,0),(678758455,27),(3,0),(7,0),(205,0),(3,0),(1035984077,24),(13,0),(3,0),(522492167,22),(5,0),(3,0),(518964953,21),(65,0),(3,0),(5,0),(11,0),(3,0),(1587411461,19),(1617804667,18),(3,0),(1299417215,17),(175252333,16),(3,0),(7,0),(5,0),(3,0),(11,0),(1165927033,15),(3,0),(5,0),(7,0),(3,0),(13,0),(341722789,13),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_237 : safe 50078015 49674240 1 237 6 :=
  scan_sound 50078015 49674240 1 237 [(3,0),(1695591413,12),(1198216555,11),(3,0),(5,0),(13,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 50078015 49674240 1 := block (n:=102) (join z_1_1_1_1_11_45 (join z_1_1_1_1_11_141 z_1_1_1_1_11_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_45 : safe 50078015 49674240 2 45 48 :=
  scan_sound 50078015 49674240 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(101196340411,0),(3,0),(13499923363,0),(7,0),(3,0),(31505143627,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_141 : safe 50078015 49674240 2 141 48 :=
  scan_sound 50078015 49674240 2 141 [(3,0),(11,0),(5,0),(3,0),(71401210387,0),(168275248651,0),(3,0),(5,0),(75898335715,0),(3,0),(7,0),(95,0),(3,0),(243307061611,0),(13,0),(3,0),(129264868099,0),(5,0),(3,0),(36959090755,0),(39418655827,0),(3,0),(5,0),(11,0),(3,0),(65,0),(57267183931,0),(3,0),(95,0),(283833097771,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(77978639611,0),(3,0),(371622252259,0),(14641026739,0),(3,0),(58392909067,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_237 : safe 50078015 49674240 2 237 6 :=
  scan_sound 50078015 49674240 2 237 [(3,0),(95,0),(122248741915,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 50078015 49674240 2 := block (n:=102) (join z_1_1_1_1_12_45 (join z_1_1_1_1_12_141 z_1_1_1_1_12_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_45 : safe 50078015 49674240 3 45 48 :=
  scan_sound 50078015 49674240 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(15320707849669,0),(3,0),(4875577607777,0),(7,0),(3,0),(115,0),(5181873494233,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_141 : safe 50078015 49674240 3 141 48 :=
  scan_sound 50078015 49674240 3 141 [(3,0),(11,0),(5,0),(3,0),(13006811147783,0),(1235,0),(3,0),(5,0),(9467138491519,0),(3,0),(7,0),(205,0),(3,0),(8185639198109,0),(13,0),(3,0),(205,0),(5,0),(3,0),(21876227490353,0),(65,0),(3,0),(5,0),(11,0),(3,0),(7394838933893,0),(54710239585531,0),(3,0),(72931549818839,0),(37193128971133,0),(3,0),(7,0),(5,0),(3,0),(11,0),(21641209710097,0),(3,0),(5,0),(7,0),(3,0),(13,0),(15034841097061,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_237 : safe 50078015 49674240 3 237 6 :=
  scan_sound 50078015 49674240 3 237 [(3,0),(65,0),(20049205513675,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 50078015 49674240 3 := block (n:=102) (join z_1_1_1_1_13_45 (join z_1_1_1_1_13_141 z_1_1_1_1_13_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_45 : safe 50078015 49674240 4 45 48 :=
  scan_sound 50078015 49674240 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2537203490062267,0),(3,0),(114863246006347,0),(7,0),(3,0),(695173217527771,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_141 : safe 50078015 49674240 4 141 48 :=
  scan_sound 50078015 49674240 4 141 [(3,0),(11,0),(5,0),(3,0),(3089836658475307,0),(3758098584765787,0),(3,0),(5,0),(2951972911431883,0),(3,0),(7,0),(454522686827467,0),(3,0),(24525153934363,0),(13,0),(3,0),(5666107878802699,0),(5,0),(3,0),(1136112186772363,0),(8383019636367787,0),(3,0),(5,0),(11,0),(3,0),(3934827927913147,0),(6032847900168379,0),(3,0),(11541801497804779,0),(5762680177565083,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3680760483397387,0),(3,0),(5,0),(7,0),(3,0),(13,0),(205,0),(3,0),(939677164677835,0),(4848154511329387,0),(3,0),(15135027176670043,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_237 : safe 50078015 49674240 4 237 6 :=
  scan_sound 50078015 49674240 4 237 [(3,0),(13465107508819195,0),(19325011911238267,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 50078015 49674240 4 := block (n:=102) (join z_1_1_1_1_14_45 (join z_1_1_1_1_14_141 z_1_1_1_1_14_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_45 : safe 50078015 49674240 5 45 47 :=
  scan_sound 50078015 49674240 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0),(23598745230960281,0),(7,0),(3,0),(115,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 50078015 49674240 5 := block (n:=47) z_1_1_1_1_15_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_45 : safe 50078015 49674240 6 45 12 :=
  scan_sound 50078015 49674240 6 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 50078015 49674240 6 := block (n:=12) z_1_1_1_1_16_45 (by decide)
private lemma row_1_1_1_1_1 : certified 50078015 49674240 [] := by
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
private lemma z_1_1_1_1_21_45 : safe 2153354645 2137121280 1 45 48 :=
  scan_sound 2153354645 2137121280 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(4229129011,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_141 : safe 2153354645 2137121280 1 141 48 :=
  scan_sound 2153354645 2137121280 1 141 [(3,0),(11,0),(5,0),(3,0),(21415185581,0),(95,0),(3,0),(5,0),(13359945253,0),(3,0),(7,0),(205,0),(3,0),(7174914791,0),(13,0),(3,0),(46639469717,0),(5,0),(3,0),(72627091211,0),(65,0),(3,0),(5,0),(11,0),(3,0),(17981646479,0),(72168988657,0),(3,0),(39863992061,0),(21726316231,0),(3,0),(7,0),(5,0),(3,0),(11,0),(61742201323,0),(3,0),(5,0),(7,0),(3,0),(13,0),(55820704879,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_237 : safe 2153354645 2137121280 1 237 14 :=
  scan_sound 2153354645 2137121280 1 237 [(3,0),(50853344351,0),(40311479233,0),(3,0),(5,0),(13,0),(3,0),(5632002371,0),(11,0),(3,0),(215,0),(7,0),(3,0),(83384018567,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 2153354645 2137121280 1 := block (n:=110) (join z_1_1_1_1_21_45 (join z_1_1_1_1_21_141 z_1_1_1_1_21_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_45 : safe 2153354645 2137121280 2 45 48 :=
  scan_sound 2153354645 2137121280 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(3609469296481,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_141 : safe 2153354645 2137121280 2 141 48 :=
  scan_sound 2153354645 2137121280 2 141 [(3,0),(11,0),(5,0),(3,0),(432975329209,0),(2001746870689,0),(3,0),(5,0),(4211409171241,0),(3,0),(7,0),(95,0),(3,0),(8964739491265,0),(13,0),(3,0),(2862811366537,0),(5,0),(3,0),(4173465753673,0),(4288644521593,0),(3,0),(5,0),(11,0),(3,0),(65,0),(9125126608177,0),(3,0),(95,0),(465133880833,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(3313376728177,0),(3,0),(1717562341417,0),(12948714627481,0),(3,0),(3467293729441,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_237 : safe 2153354645 2137121280 2 237 14 :=
  scan_sound 2153354645 2137121280 2 237 [(3,0),(95,0),(10413291591121,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(6591163519153,0),(7,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 2153354645 2137121280 2 := block (n:=110) (join z_1_1_1_1_22_45 (join z_1_1_1_1_22_141 z_1_1_1_1_22_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_45 : safe 2153354645 2137121280 3 45 48 :=
  scan_sound 2153354645 2137121280 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(544557589894411,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_141 : safe 2153354645 2137121280 3 141 48 :=
  scan_sound 2153354645 2137121280 3 141 [(3,0),(11,0),(5,0),(3,0),(852267609560981,0),(1235,0),(3,0),(5,0),(377561181857533,0),(3,0),(7,0),(205,0),(3,0),(799732141051223,0),(13,0),(3,0),(205,0),(5,0),(3,0),(80431718010131,0),(65,0),(3,0),(5,0),(11,0),(3,0),(430322231987471,0),(2034049378133617,0),(3,0),(2019543920233733,0),(633321595651831,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2489864162527411,0),(3,0),(5,0),(7,0),(3,0),(13,0),(3143256398418607,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_237 : safe 2153354645 2137121280 3 237 14 :=
  scan_sound 2153354645 2137121280 3 237 [(3,0),(65,0),(5043692418427105,0),(3,0),(5,0),(13,0),(3,0),(1763448062229947,0),(11,0),(3,0),(215,0),(7,0),(3,0),(2506374608661047,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 2153354645 2137121280 3 := block (n:=110) (join z_1_1_1_1_23_45 (join z_1_1_1_1_23_141 z_1_1_1_1_23_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_45 : safe 2153354645 2137121280 4 45 48 :=
  scan_sound 2153354645 2137121280 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(137048086626703633,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_141 : safe 2153354645 2137121280 4 141 16 :=
  scan_sound 2153354645 2137121280 4 141 [(3,0),(11,0),(5,0),(3,0),(40284264425836801,0),(121234928193126289,0),(3,0),(5,0),(229515895737092065,0),(3,0),(7,0),(202770669343842529,0),(3,0),(60855917543480785,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 2153354645 2137121280 4 := block (n:=64) (join z_1_1_1_1_24_45 z_1_1_1_1_24_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_45 : safe 2153354645 2137121280 5 45 15 :=
  scan_sound 2153354645 2137121280 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 2153354645 2137121280 5 := block (n:=15) z_1_1_1_1_25_45 (by decide)
private lemma b_1_1_1_1_26 : barrier 2153354645 2137121280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 2153354645 2137121280 [] := by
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

private lemma row_1_1_1_1 : certified 1164605 1128960 [43] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 8284558483 (by decide)) (takeCase (fun _ => quick 179571259705 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 56379586065409 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_45 : safe 2053198615 2037826560 1 45 48 :=
  scan_sound 2053198615 2037826560 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(4908049193,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_141 : safe 2053198615 2037826560 1 141 48 :=
  scan_sound 2053198615 2037826560 1 141 [(3,0),(11,0),(5,0),(3,0),(47742278263,0),(95,0),(3,0),(5,0),(64062746975,1),(3,0),(7,0),(205,0),(3,0),(67021036549,0),(13,0),(3,0),(57600730543,0),(5,0),(3,0),(26899056433,0),(65,0),(3,0),(5,0),(11,0),(3,0),(25055426173,0),(52510225667,0),(3,0),(8093147239,0),(38614024613,0),(3,0),(7,0),(5,0),(3,0),(11,0),(40713820625,0),(3,0),(5,0),(7,0),(3,0),(13,0),(40467558941,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_237 : safe 2053198615 2037826560 1 237 15 :=
  scan_sound 2053198615 2037826560 1 237 [(3,0),(48999732973,0),(33477665651,0),(3,0),(5,0),(13,0),(3,0),(75008073817,0),(11,0),(3,0),(215,0),(7,0),(3,0),(60372182245,0),(5,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2053198615 2037826560 1 := block (n:=111) (join z_1_1_1_2_11_45 (join z_1_1_1_2_11_141 z_1_1_1_2_11_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_45 : safe 2053198615 2037826560 2 45 48 :=
  scan_sound 2053198615 2037826560 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(4196802639443,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_141 : safe 2053198615 2037826560 2 141 48 :=
  scan_sound 2053198615 2037826560 2 141 [(3,0),(11,0),(5,0),(3,0),(3070003875803,0),(4312527392531,0),(3,0),(5,0),(1481575669547,0),(3,0),(7,0),(95,0),(3,0),(7760854869875,0),(13,0),(3,0),(8940826988363,0),(5,0),(3,0),(1757234918027,0),(4562596754459,0),(3,0),(5,0),(11,0),(3,0),(65,0),(3402884930243,0),(3,0),(95,0),(923362241075,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(19623515486339,0),(3,0),(5510265134123,0),(17029695286139,0),(3,0),(21203294041619,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_237 : safe 2053198615 2037826560 2 237 15 :=
  scan_sound 2053198615 2037826560 2 237 [(3,0),(95,0),(20343604183715,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(2728480712003,0),(7,0),(3,0),(65,0),(5,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2053198615 2037826560 2 := block (n:=111) (join z_1_1_1_2_12_45 (join z_1_1_1_2_12_141 z_1_1_1_2_12_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_45 : safe 2053198615 2037826560 3 45 48 :=
  scan_sound 2053198615 2037826560 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(588245357734193,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_141 : safe 2053198615 2037826560 3 141 48 :=
  scan_sound 2053198615 2037826560 3 141 [(3,0),(11,0),(5,0),(3,0),(200216772838063,0),(1235,0),(3,0),(5,0),(162621228614759,0),(3,0),(7,0),(205,0),(3,0),(1418512730394709,0),(13,0),(3,0),(205,0),(5,0),(3,0),(951870497362633,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1105402050388477,0),(405291307253891,0),(3,0),(2787860353802239,0),(2166151502089013,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2772619449512873,0),(3,0),(5,0),(7,0),(3,0),(13,0),(3472957727293661,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_237 : safe 2053198615 2037826560 3 237 15 :=
  scan_sound 2053198615 2037826560 3 237 [(3,0),(65,0),(405550070570195,0),(3,0),(5,0),(13,0),(3,0),(1011162552685633,0),(11,0),(3,0),(215,0),(7,0),(3,0),(6000170601844981,0),(5,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2053198615 2037826560 3 := block (n:=111) (join z_1_1_1_2_13_45 (join z_1_1_1_2_13_141 z_1_1_1_2_13_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_45 : safe 2053198615 2037826560 4 45 48 :=
  scan_sound 2053198615 2037826560 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(92227533918153827,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_141 : safe 2053198615 2037826560 4 141 17 :=
  scan_sound 2053198615 2037826560 4 141 [(3,0),(11,0),(5,0),(3,0),(51915743774728499,0),(192926044444366307,0),(3,0),(5,0),(42881634256821203,0),(3,0),(7,0),(36952780919144147,0),(3,0),(182753511132441251,0),(13,0),(3,0),(271074927604957715,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2053198615 2037826560 4 := block (n:=65) (join z_1_1_1_2_14_45 z_1_1_1_2_14_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_45 : safe 2053198615 2037826560 5 45 15 :=
  scan_sound 2053198615 2037826560 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 2053198615 2037826560 5 := block (n:=15) z_1_1_1_2_15_45 (by decide)
private lemma b_1_1_1_2_16 : barrier 2053198615 2037826560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2053198615 2037826560 [] := by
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_21_45 : safe 88287540445 87672856320 1 45 48 :=
  scan_sound 88287540445 87672856320 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_21_141 : safe 88287540445 87672856320 1 141 48 :=
  scan_sound 88287540445 87672856320 1 141 [(3,0),(11,0),(5,0),(3,0),(2038010560741,0),(95,0),(3,0),(5,0),(2359236635549,0),(3,0),(7,0),(205,0),(3,0),(264802737295,0),(13,0),(3,0),(1963871220877,0),(5,0),(3,0),(1937422451731,0),(65,0),(3,0),(5,0),(11,0),(3,0),(297628002295,0),(2273497304201,0),(3,0),(3351327642805,0),(459775182191,0),(3,0),(7,0),(5,0),(3,0),(11,0),(621437878259,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2461601598167,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_21_237 : safe 88287540445 87672856320 1 237 25 :=
  scan_sound 88287540445 87672856320 1 237 [(3,0),(1459844215111,0),(2198441799641,0),(3,0),(5,0),(13,0),(3,0),(446118089611,0),(11,0),(3,0),(215,0),(7,0),(3,0),(2840333358895,0),(5,0),(3,0),(2755860491821,0),(2101171718183,0),(3,0),(5,0),(3015059558501,0),(3,0),(826433203633,0),(4812402892139,0),(3,0)] (by decide)
private lemma b_1_1_1_2_21 : barrier 88287540445 87672856320 1 := block (n:=121) (join z_1_1_1_2_21_45 (join z_1_1_1_2_21_141 z_1_1_1_2_21_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_22_45 : safe 88287540445 87672856320 2 45 48 :=
  scan_sound 88287540445 87672856320 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_22_141 : safe 88287540445 87672856320 2 141 48 :=
  scan_sound 88287540445 87672856320 2 141 [(3,0),(11,0),(5,0),(3,0),(305301978753041,0),(143226477758393,0),(3,0),(5,0),(68739712878593,0),(3,0),(7,0),(95,0),(3,0),(187184813847257,0),(13,0),(3,0),(425509515096929,0),(5,0),(3,0),(503900818417697,0),(10104960769745,0),(3,0),(5,0),(11,0),(3,0),(65,0),(475371735428297,0),(3,0),(95,0),(310493572306457,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(456836157128969,0),(3,0),(755344064253185,0),(44714012033009,0),(3,0),(698961015521465,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_22_237 : safe 88287540445 87672856320 2 237 25 :=
  scan_sound 88287540445 87672856320 2 237 [(3,0),(95,0),(34809571034729,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(370620994806857,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(30063884940905,0),(3,0),(5,0),(95,0),(3,0),(877985382090329,0),(1016561592445169,0),(3,0)] (by decide)
private lemma b_1_1_1_2_22 : barrier 88287540445 87672856320 2 := block (n:=121) (join z_1_1_1_2_22_45 (join z_1_1_1_2_22_141 z_1_1_1_2_22_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_23_45 : safe 88287540445 87672856320 3 45 48 :=
  scan_sound 88287540445 87672856320 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_23_141 : safe 88287540445 87672856320 3 141 48 :=
  scan_sound 88287540445 87672856320 3 141 [(3,0),(11,0),(5,0),(3,0),(58348386314425741,0),(1235,0),(3,0),(5,0),(28679179240556213,0),(3,0),(7,0),(205,0),(3,0),(78140115903611263,0),(13,0),(3,0),(205,0),(5,0),(3,0),(41543790858906331,0),(65,0),(3,0),(5,0),(11,0),(3,0),(61079693849242231,0),(76320269098320137,0),(3,0),(24970948006685053,0),(137740284739740191,0),(3,0),(7,0),(5,0),(3,0),(11,0),(75208611013234043,0),(3,0),(5,0),(7,0),(3,0),(13,0),(20410351148185367,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_23_237 : safe 88287540445 87672856320 3 237 6 :=
  scan_sound 88287540445 87672856320 3 237 [(3,0),(65,0),(8520691368285689,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_1_1_1_2_23 : barrier 88287540445 87672856320 3 := block (n:=102) (join z_1_1_1_2_23_45 (join z_1_1_1_2_23_141 z_1_1_1_2_23_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_24_45 : safe 88287540445 87672856320 4 45 19 :=
  scan_sound 88287540445 87672856320 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_2_24 : barrier 88287540445 87672856320 4 := block (n:=19) z_1_1_1_2_24_45 (by decide)
private lemma b_1_1_1_2_25 : barrier 88287540445 87672856320 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_26 : barrier 88287540445 87672856320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_2 : certified 88287540445 87672856320 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_2_21
  · exact b_1_1_1_2_22
  · exact b_1_1_1_2_23
  · exact b_1_1_1_2_24
  · exact b_1_1_1_2_25
  · exact b_1_1_1_2_26

private lemma row_1_1_1_2 : certified 47748805 46314240 [43] := branch (takeCase row_1_1_1_2_1 (takeCase row_1_1_1_2_2 (takeCase (fun _ => quick 25647273563 (by decide)) (takeCase (fun _ => quick 21217654940561 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 1957701005 1898910720 [43] := branch (takeCase (fun _ => quick 10392160651 (by decide)) (takeCase (fun _ => quick 95010571297 (by decide)) (takeCase (fun _ => quick 11837793276643 (by decide)) (takeCase (fun _ => quick 510937239747625 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 80265741205 77855366400 [43] := branch (takeCase (fun _ => quick 426693225107 (by decide)) (takeCase (fun _ => quick 17586405769529 (by decide)) (takeCase (fun _ => quick 267594843182123 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 3290895389405 3192070049280 [43] := branch (takeCase (fun _ => quick 18158189700187 (by decide)) (takeCase (fun _ => quick 73587498378385 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 134926710965605 130874872047360 [43] := branch (takeCase (fun _ => quick 215 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [41, 43] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_45 : safe 1151794345 1144577280 1 45 48 :=
  scan_sound 1151794345 1144577280 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_141 : safe 1151794345 1144577280 1 141 48 :=
  scan_sound 1151794345 1144577280 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(205,0),(3,0),(19224050875,0),(13,0),(3,0),(21264609937,0),(5,0),(3,0),(36918645391,0),(65,0),(3,0),(5,0),(11,0),(3,0),(28515511363,0),(14221774397,0),(3,0),(38753485273,0),(9672498971,0),(3,0),(7,0),(5,0),(3,0),(11,0),(31632062447,0),(3,0),(5,0),(7,0),(3,0),(13,0),(26985810083,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_237 : safe 1151794345 1144577280 1 237 41 :=
  scan_sound 1151794345 1144577280 1 237 [(3,0),(20811636691,0),(44926760909,0),(3,0),(5,0),(13,0),(3,0),(1145912167,0),(11,0),(3,0),(215,0),(7,0),(3,0),(48387734491,0),(5,0),(3,0),(58261681,0),(8569094195,0),(3,0),(5,0),(12201494345,0),(3,0),(2177111173,0),(39021158087,0),(3,0),(7,0),(17,0),(3,0),(41473905145,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(16386814991,0),(3,0),(65,0),(68936802533,0),(3,0),(23121518017,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1151794345 1144577280 1 := block (n:=137) (join z_1_1_2_1_11_45 (join z_1_1_2_1_11_141 z_1_1_2_1_11_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_45 : safe 1151794345 1144577280 2 45 48 :=
  scan_sound 1151794345 1144577280 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_141 : safe 1151794345 1144577280 2 141 48 :=
  scan_sound 1151794345 1144577280 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(95,0),(3,0),(97432968653,0),(13,0),(3,0),(1707386296565,0),(5,0),(3,0),(6269282369717,0),(3245498474021,0),(3,0),(5,0),(11,0),(3,0),(65,0),(7975351774589,0),(3,0),(95,0),(3384845453069,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(9824609847485,0),(3,0),(1050142453013,0),(861391581125,0),(3,0),(10221799238957,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_237 : safe 1151794345 1144577280 2 237 41 :=
  scan_sound 1151794345 1144577280 2 237 [(3,0),(95,0),(3199528778141,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(1499994709757,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(9804887749277,0),(3,0),(5,0),(95,0),(3,0),(10988321114189,0),(692785093829,0),(3,0),(7,0),(17,0),(3,0),(11266968871493,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(21323125242893,0),(3,0),(7825308054485,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1151794345 1144577280 2 := block (n:=137) (join z_1_1_2_1_12_45 (join z_1_1_2_1_12_141 z_1_1_2_1_12_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_45 : safe 1151794345 1144577280 3 45 48 :=
  scan_sound 1151794345 1144577280 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_141 : safe 1151794345 1144577280 3 141 48 :=
  scan_sound 1151794345 1144577280 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(205,0),(3,0),(2379807313003,0),(13,0),(3,0),(205,0),(5,0),(3,0),(1250751822296311,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1041132101804227,0),(90040439211197,0),(3,0),(336618995061313,0),(516795215640971,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1939568731880471,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1657286960728547,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_237 : safe 1151794345 1144577280 3 237 41 :=
  scan_sound 1151794345 1144577280 3 237 [(3,0),(65,0),(448133021645933,0),(3,0),(5,0),(13,0),(3,0),(2615122099457407,0),(11,0),(3,0),(215,0),(7,0),(3,0),(142287058068427,0),(5,0),(3,0),(2843605351145161,0),(2577701039322515,0),(3,0),(5,0),(3825846304843793,0),(3,0),(65,0),(3871231672998047,0),(3,0),(7,0),(17,0),(3,0),(2458756405588897,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(6884718633359477,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1151794345 1144577280 3 := block (n:=137) (join z_1_1_2_1_13_45 (join z_1_1_2_1_13_141 z_1_1_2_1_13_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_45 : safe 1151794345 1144577280 4 45 48 :=
  scan_sound 1151794345 1144577280 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_141 : safe 1151794345 1144577280 4 141 28 :=
  scan_sound 1151794345 1144577280 4 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(157306272966893165,0),(3,0),(77640866561065373,0),(13,0),(3,0),(154486012632686381,0),(5,0),(3,0),(70991363167173293,0),(185282597991465869,0),(3,0),(5,0),(11,0),(3,0),(279870771285677309,0),(268652350443709181,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1151794345 1144577280 4 := block (n:=76) (join z_1_1_2_1_14_45 z_1_1_2_1_14_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_45 : safe 1151794345 1144577280 5 45 19 :=
  scan_sound 1151794345 1144577280 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1151794345 1144577280 5 := block (n:=19) z_1_1_2_1_15_45 (by decide)
private lemma b_1_1_2_1_16 : barrier 1151794345 1144577280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1151794345 1144577280 [] := by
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
private lemma z_1_1_2_1_21_45 : safe 49527156835 49242836160 1 45 48 :=
  scan_sound 49527156835 49242836160 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_141 : safe 49527156835 49242836160 1 141 48 :=
  scan_sound 49527156835 49242836160 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(936568648237,0),(65,0),(3,0),(5,0),(11,0),(3,0),(806569451593,0),(730342854071,0),(3,0),(398359697035,0),(562326118097,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1590069990221,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1694234137961,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_237 : safe 49527156835 49242836160 1 237 48 :=
  scan_sound 49527156835 49242836160 1 237 [(3,0),(1524770549497,0),(162904006631,0),(3,0),(5,0),(13,0),(3,0),(723000702901,0),(11,0),(3,0),(215,0),(7,0),(3,0),(874251434257,0),(5,0),(3,0),(1792964725267,0),(708019422233,0),(3,0),(5,0),(178922263259,0),(3,0),(2622955697935,0),(1492609629653,0),(3,0),(7,0),(17,0),(3,0),(211369513195,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1505526829997,0),(3,0),(65,0),(2180477599535,0),(3,0),(669775675075,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(2221026061061,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_333 : safe 49527156835 49242836160 1 333 8 :=
  scan_sound 49527156835 49242836160 1 333 [(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(3183282651925,0)] (by decide)
private lemma b_1_1_2_1_21 : barrier 49527156835 49242836160 1 := block (n:=152) (join (join z_1_1_2_1_21_45 z_1_1_2_1_21_141) (join z_1_1_2_1_21_237 z_1_1_2_1_21_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_45 : safe 49527156835 49242836160 2 45 48 :=
  scan_sound 49527156835 49242836160 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_141 : safe 49527156835 49242836160 2 141 48 :=
  scan_sound 49527156835 49242836160 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(188948178915359,0),(105663700291631,0),(3,0),(5,0),(11,0),(3,0),(65,0),(203984451053687,0),(3,0),(95,0),(249250909660007,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(233304521140151,0),(3,0),(201058044462719,0),(319739918285135,0),(3,0),(416760062301959,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_237 : safe 49527156835 49242836160 2 237 48 :=
  scan_sound 49527156835 49242836160 2 237 [(3,0),(95,0),(401614581795479,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(395266656669239,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(680416137236183,0),(3,0),(5,0),(95,0),(3,0),(340178215686119,0),(605682797648015,0),(3,0),(7,0),(17,0),(3,0),(159466469956751,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(46467975612455,0),(3,0),(69398628261695,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(28619981533295,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_333 : safe 49527156835 49242836160 2 333 8 :=
  scan_sound 49527156835 49242836160 2 333 [(3,0),(5,0),(215,0),(3,0),(11,0),(7,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_2_1_22 : barrier 49527156835 49242836160 2 := block (n:=152) (join (join z_1_1_2_1_22_45 z_1_1_2_1_22_141) (join z_1_1_2_1_22_237 z_1_1_2_1_22_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_45 : safe 49527156835 49242836160 3 45 48 :=
  scan_sound 49527156835 49242836160 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_141 : safe 49527156835 49242836160 3 141 48 :=
  scan_sound 49527156835 49242836160 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(37767426876517477,0),(65,0),(3,0),(5,0),(11,0),(3,0),(8165187625565641,0),(53515401917482679,0),(3,0),(70573446347238211,0),(59805093492721697,0),(3,0),(7,0),(5,0),(3,0),(11,0),(67924195233808325,0),(3,0),(5,0),(7,0),(3,0),(13,0),(42427712305928489,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_237 : safe 49527156835 49242836160 3 237 25 :=
  scan_sound 49527156835 49242836160 3 237 [(3,0),(65,0),(75741364019190983,0),(3,0),(5,0),(13,0),(3,0),(123589300708473853,0),(11,0),(3,0),(215,0),(7,0),(3,0),(112477581145491169,0),(5,0),(3,0),(108760418463593947,0),(89320268936944697,0),(3,0),(5,0),(1609098071454131,0),(3,0),(65,0),(61633314786872669,0),(3,0)] (by decide)
private lemma b_1_1_2_1_23 : barrier 49527156835 49242836160 3 := block (n:=121) (join z_1_1_2_1_23_45 (join z_1_1_2_1_23_141 z_1_1_2_1_23_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_24_45 : safe 49527156835 49242836160 4 45 24 :=
  scan_sound 49527156835 49242836160 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0)] (by decide)
private lemma b_1_1_2_1_24 : barrier 49527156835 49242836160 4 := block (n:=24) z_1_1_2_1_24_45 (by decide)
private lemma b_1_1_2_1_25 : barrier 49527156835 49242836160 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_26 : barrier 49527156835 49242836160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_2 : certified 49527156835 49242836160 [] := by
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

private lemma row_1_1_2_1 : certified 26785915 26013120 [43] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase (fun _ => quick 155586798821 (by decide)) (takeCase (fun _ => quick 13060929894767 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_45 : safe 47223568145 46954920320 1 45 48 :=
  scan_sound 47223568145 46954920320 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_141 : safe 47223568145 46954920320 1 141 48 :=
  scan_sound 47223568145 46954920320 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(739571548151,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1139153479307,0),(1284124690165,0),(3,0),(1633023075377,0),(974814887331,0),(3,0),(7,0),(5,0),(3,0),(11,0),(159551102551,0),(3,0),(5,0),(7,0),(3,0),(13,0),(787025587179,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_237 : safe 47223568145 46954920320 1 237 48 :=
  scan_sound 47223568145 46954920320 1 237 [(3,0),(1298896924571,0),(108126910981,0),(3,0),(5,0),(13,0),(3,0),(2233963634447,0),(11,0),(3,0),(215,0),(7,0),(3,0),(572773308515,0),(5,0),(3,0),(1934293155401,0),(1785356069115,0),(3,0),(5,0),(1274287085857,0),(3,0),(380480278781,0),(1016112819055,0),(3,0),(7,0),(17,0),(3,0),(1710468434513,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(30370853239,0),(3,0),(65,0),(1356287665757,0),(3,0),(2150471700185,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(770028106495,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_333 : safe 47223568145 46954920320 1 333 10 :=
  scan_sound 47223568145 46954920320 1 333 [(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(1792266640943,0),(2682938260281,0),(3,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 47223568145 46954920320 1 := block (n:=154) (join (join z_1_1_2_2_11_45 z_1_1_2_2_11_141) (join z_1_1_2_2_11_237 z_1_1_2_2_11_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_45 : safe 47223568145 46954920320 2 45 48 :=
  scan_sound 47223568145 46954920320 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_141 : safe 47223568145 46954920320 2 141 48 :=
  scan_sound 47223568145 46954920320 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(119336415457837,0),(53344635728413,0),(3,0),(5,0),(11,0),(3,0),(65,0),(271518882070069,0),(3,0),(95,0),(77680040113477,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(68716896426613,0),(3,0),(38645065227661,0),(439877966490685,0),(3,0),(227526694770405,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_237 : safe 47223568145 46954920320 2 237 48 :=
  scan_sound 47223568145 46954920320 2 237 [(3,0),(95,0),(216454760053333,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(488222974584501,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(263354696747221,0),(3,0),(5,0),(95,0),(3,0),(619270013558533,0),(607598799363133,0),(3,0),(7,0),(17,0),(3,0),(806070281879997,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(506461903947589,0),(3,0),(293683089075021,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(554777036417053,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_333 : safe 47223568145 46954920320 2 333 10 :=
  scan_sound 47223568145 46954920320 2 333 [(3,0),(5,0),(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 47223568145 46954920320 2 := block (n:=154) (join (join z_1_1_2_2_12_45 z_1_1_2_2_12_141) (join z_1_1_2_2_12_237 z_1_1_2_2_12_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_45 : safe 47223568145 46954920320 3 45 48 :=
  scan_sound 47223568145 46954920320 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_141 : safe 47223568145 46954920320 3 141 48 :=
  scan_sound 47223568145 46954920320 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(40815922843479071,0),(65,0),(3,0),(5,0),(11,0),(3,0),(38422488445978379,0),(27709568959014517,0),(3,0),(1261626597226073,0),(3877818094774931,0),(3,0),(7,0),(5,0),(3,0),(11,0),(44359577108984383,0),(3,0),(5,0),(7,0),(3,0),(13,0),(76551036533222187,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_237 : safe 47223568145 46954920320 3 237 27 :=
  scan_sound 47223568145 46954920320 3 237 [(3,0),(65,0),(102282773886803621,0),(3,0),(5,0),(13,0),(3,0),(40732083906134375,0),(11,0),(3,0),(215,0),(7,0),(3,0),(78461071324443347,0),(5,0),(3,0),(134763529105839521,0),(71327355897188187,0),(3,0),(5,0),(155866672983574953,0),(3,0),(65,0),(31610438359625607,0),(3,0),(7,0),(17,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 47223568145 46954920320 3 := block (n:=123) (join z_1_1_2_2_13_45 (join z_1_1_2_2_13_141 z_1_1_2_2_13_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_45 : safe 47223568145 46954920320 4 45 25 :=
  scan_sound 47223568145 46954920320 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 47223568145 46954920320 4 := block (n:=25) z_1_1_2_2_14_45 (by decide)
private lemma b_1_1_2_2_15 : barrier 47223568145 46954920320 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 47223568145 46954920320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 47223568145 46954920320 [] := by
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

private lemma row_1_1_2_2 : certified 1098222515 1067157280 [43] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 28646784223 (by decide)) (takeCase (fun _ => quick 313914092381 (by decide)) (takeCase (fun _ => quick 500465373991927 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_3 : certified 45027123115 43754067840 [43] := branch (takeCase (fun _ => quick 61117902509 (by decide)) (takeCase (fun _ => quick 10926099810695 (by decide)) (takeCase (fun _ => quick 531657628133141 (by decide)) (takeCase (fun _ => quick 16130512266168383 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_4 : certified 1846112047715 1793917400800 [43] := branch (takeCase (fun _ => quick 4782171964389 (by decide)) (takeCase (fun _ => quick 447764527116943 (by decide)) (takeCase (fun _ => quick 21825241383442701 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_5 : certified 75690593956315 73550614052160 [43] := branch (takeCase (fun _ => quick 83787933978461 (by decide)) (takeCase (fun _ => quick 24171364525902551 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_6 : certified 3103314352208915 3015575176757920 [43] := branch (takeCase (fun _ => quick 215 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [41, 43] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_45 : safe 26491269935 26327347200 1 45 48 :=
  scan_sound 26491269935 26327347200 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_141 : safe 26491269935 26327347200 1 141 48 :=
  scan_sound 26491269935 26327347200 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(205,0),(3,0),(774064616189,0),(13,0),(3,0),(119197077911,0),(5,0),(3,0),(135145713737,0),(65,0),(3,0),(5,0),(11,0),(3,0),(846838777013,0),(517224278731,0),(3,0),(323900887439,0),(309426712477,0),(3,0),(7,0),(5,0),(3,0),(11,0),(126727819753,0),(3,0),(5,0),(7,0),(3,0),(13,0),(406463260501,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_237 : safe 26491269935 26327347200 1 237 43 :=
  scan_sound 26491269935 26327347200 1 237 [(3,0),(927389902757,0),(123449869243,0),(3,0),(5,0),(13,0),(3,0),(878017825073,0),(11,0),(3,0),(215,0),(7,0),(3,0),(1257431900381,0),(5,0),(3,0),(1405905550967,0),(1238187533893,0),(3,0),(5,0),(183365467039,0),(3,0),(191660987843,0),(543260398801,0),(3,0),(7,0),(17,0),(3,0),(614789166191,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(493106718409,0),(3,0),(65,0),(654908119651,0),(3,0),(1593266072039,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 26491269935 26327347200 1 := block (n:=139) (join z_1_1_3_1_11_45 (join z_1_1_3_1_11_141 z_1_1_3_1_11_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_45 : safe 26491269935 26327347200 2 45 48 :=
  scan_sound 26491269935 26327347200 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_141 : safe 26491269935 26327347200 2 141 48 :=
  scan_sound 26491269935 26327347200 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(95,0),(3,0),(21542107733947,0),(13,0),(3,0),(101638949896147,0),(5,0),(3,0),(444231078163,0),(97130328040483,0),(3,0),(5,0),(11,0),(3,0),(65,0),(166803748643467,0),(3,0),(95,0),(109732085862523,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(149917553224267,0),(3,0),(116394117778867,0),(274845813850243,0),(3,0),(26796261970267,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_237 : safe 26491269935 26327347200 2 237 43 :=
  scan_sound 26491269935 26327347200 2 237 [(3,0),(95,0),(257022954381163,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(268184807173387,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(10153518431083,0),(3,0),(5,0),(95,0),(3,0),(167686452088123,0),(137635727645827,0),(3,0),(7,0),(17,0),(3,0),(373860456250627,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(200799154484347,0),(3,0),(314868172382707,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 26491269935 26327347200 2 := block (n:=139) (join z_1_1_3_1_12_45 (join z_1_1_3_1_12_141 z_1_1_3_1_12_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_45 : safe 26491269935 26327347200 3 45 48 :=
  scan_sound 26491269935 26327347200 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_141 : safe 26491269935 26327347200 3 141 48 :=
  scan_sound 26491269935 26327347200 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(205,0),(3,0),(10803734818019021,0),(13,0),(3,0),(205,0),(5,0),(3,0),(8491573157748257,0),(65,0),(3,0),(5,0),(11,0),(3,0),(28035204813603893,0),(1399479188376139,0),(3,0),(24512349412526951,0),(40535084803311277,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4860569830474753,0),(3,0),(5,0),(7,0),(3,0),(13,0),(19204837000296469,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_237 : safe 26491269935 26327347200 3 237 43 :=
  scan_sound 26491269935 26327347200 3 237 [(3,0),(65,0),(68897726871410203,0),(3,0),(5,0),(13,0),(3,0),(20924146252504793,0),(11,0),(3,0),(215,0),(7,0),(3,0),(72885380780684909,0),(5,0),(3,0),(67098118961775647,0),(104571098256025573,0),(3,0),(5,0),(77620284588113431,0),(3,0),(65,0),(22561405615161529,0),(3,0),(7,0),(17,0),(3,0),(59391733379199239,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(115864147588626259,0),(3,0),(65,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 26491269935 26327347200 3 := block (n:=139) (join z_1_1_3_1_13_45 (join z_1_1_3_1_13_141 z_1_1_3_1_13_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_45 : safe 26491269935 26327347200 4 45 30 :=
  scan_sound 26491269935 26327347200 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 26491269935 26327347200 4 := block (n:=30) z_1_1_3_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_15_45 : safe 26491269935 26327347200 5 45 2 :=
  scan_sound 26491269935 26327347200 5 45 [(3,0),(0,0)] (by decide)
private lemma b_1_1_3_1_15 : barrier 26491269935 26327347200 5 := block (n:=2) z_1_1_3_1_15_45 (by decide)
private lemma b_1_1_3_1_16 : barrier 26491269935 26327347200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 26491269935 26327347200 [] := by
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

private lemma row_1_1_3_1 : certified 616076045 598348800 [43] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 45267645601 (by decide)) (takeCase (fun _ => quick 9210283645027 (by decide)) (takeCase (fun _ => quick 239617399219369 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_3_2 : certified 25259117845 24546547200 [43] := branch (takeCase (fun _ => quick 71854680083 (by decide)) (takeCase (fun _ => quick 8768213489081 (by decide)) (takeCase (fun _ => quick 204856011167147 (by decide)) (takeCase (fun _ => quick 8119287570337409 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_3 : certified 1035623831645 1006422681600 [43] := branch (takeCase (fun _ => quick 8138086192603 (by decide)) (takeCase (fun _ => quick 128613473026321 (by decide)) (takeCase (fun _ => quick 2583847292588467 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_4 : certified 42460577097445 41263344192000 [43] := branch (takeCase (fun _ => quick 85876129355363 (by decide)) (takeCase (fun _ => quick 7695787547049641 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_5 : certified 1740883660995245 1691797126118400 [43] := branch (takeCase (fun _ => quick 9335650490344363 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [41, 43] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 14169749035 13762069440 [43] := branch (takeCase (fun _ => quick 66372373037 (by decide)) (takeCase (fun _ => quick 3687025739591 (by decide)) (takeCase (fun _ => quick 202807876665749 (by decide)) (takeCase (fun _ => quick 5940743606875775 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_4_2 : certified 580959710435 564572515360 [43] := branch (takeCase (fun _ => quick 1485767718885 (by decide)) (takeCase (fun _ => quick 57578934605551 (by decide)) (takeCase (fun _ => quick 8395240396405389 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3 : certified 23819348127835 23147800798080 [43] := branch (takeCase (fun _ => quick 81627715026653 (by decide)) (takeCase (fun _ => quick 3323984558142743 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 976593273241235 949060160389600 [43] := branch (takeCase (fun _ => quick 7621206600485781 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [41, 43] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 325904227805 316527644160 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 13362073340005 12985169783040 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 547845006940205 532399497477120 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [41, 43] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7495797239515 7280135862720 [43] := branch (takeCase (fun _ => quick 55103585107805 (by decide)) (takeCase (fun _ => quick 1710047879543447 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 307327686820115 298658906939680 [43] := branch (takeCase (fun _ => quick 657956438778517 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [41, 43] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 172403336508845 167443124889600 [43] := branch (takeCase (fun _ => quick 1402971974252203 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [41, 43] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [41, 43] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 41, 43] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_45 : safe 951482285 946294272 1 45 48 :=
  scan_sound 951482285 946294272 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_141 : safe 951482285 946294272 1 141 48 :=
  scan_sound 951482285 946294272 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(32535990407,0),(16087311865,0),(3,0),(180290977637,0),(19282828927,0),(3,0),(7,0),(5,0),(3,0),(11,0),(193470371011,0),(3,0),(5,0),(7,0),(3,0),(13,0),(52988503399,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_237 : safe 951482285 946294272 1 237 48 :=
  scan_sound 951482285 946294272 1 237 [(3,0),(27521971415,0),(19613276233,0),(3,0),(5,0),(13,0),(3,0),(117276635867,0),(11,0),(3,0),(43,0),(7,0),(3,0),(79240678463,0),(5,0),(3,0),(18183846749,0),(98131983799,0),(3,0),(5,0),(215540087317,0),(3,0),(26903931041,0),(105794572987,0),(3,0),(7,0),(17,0),(3,0),(155944978181,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(242433389155,0),(3,0),(13,0),(7561474945,0),(3,0),(248702442797,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(308186211211,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_333 : safe 951482285 946294272 1 333 17 :=
  scan_sound 951482285 946294272 1 333 [(3,0),(5,0),(13,0),(3,0),(11,0),(7,0),(3,0),(178522540667,0),(43613762317,0),(3,0),(164840342105,0),(5,0),(3,0),(43374183647,0),(19,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 951482285 946294272 1 := block (n:=161) (join (join z_1_2_1_1_11_45 z_1_2_1_1_11_141) (join z_1_2_1_1_11_237 z_1_2_1_1_11_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_45 : safe 951482285 946294272 2 45 48 :=
  scan_sound 951482285 946294272 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_141 : safe 951482285 946294272 2 141 48 :=
  scan_sound 951482285 946294272 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(13,0),(1172826335545,0),(3,0),(19,0),(21284204727433,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(8832583412857,0),(3,0),(48854830695409,0),(8414536095457,0),(3,0),(18876265362985,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_237 : safe 951482285 946294272 2 237 48 :=
  scan_sound 951482285 946294272 2 237 [(3,0),(19,0),(8469163819225,0),(3,0),(5,0),(13,0),(3,0),(43,0),(11,0),(3,0),(18231081024697,0),(7,0),(3,0),(13,0),(5,0),(3,0),(13,0),(38570118929113,0),(3,0),(5,0),(19,0),(3,0),(51867383939785,0),(64481721538273,0),(3,0),(7,0),(17,0),(3,0),(58128340552801,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(43,0),(3,0),(19,0),(53072923286665,0),(3,0),(71497794533041,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(14677226216641,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_333 : safe 951482285 946294272 2 333 17 :=
  scan_sound 951482285 946294272 2 333 [(3,0),(5,0),(43,0),(3,0),(11,0),(7,0),(3,0),(13,0),(19,0),(3,0),(19,0),(5,0),(3,0),(117082696593865,0),(19,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 951482285 946294272 2 := block (n:=161) (join (join z_1_2_1_1_12_45 z_1_2_1_1_12_141) (join z_1_2_1_1_12_237 z_1_2_1_1_12_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_45 : safe 951482285 946294272 3 45 48 :=
  scan_sound 951482285 946294272 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_141 : safe 951482285 946294272 3 141 48 :=
  scan_sound 951482285 946294272 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(1845415466494727,0),(173862991715449,0),(3,0),(319256242676141,0),(429978675722287,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2694607484616139,0),(3,0),(5,0),(7,0),(3,0),(13,0),(138254398827943,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_237 : safe 951482285 946294272 3 237 48 :=
  scan_sound 951482285 946294272 3 237 [(3,0),(65,0),(6634082219799145,0),(3,0),(5,0),(13,0),(3,0),(2364222529728275,0),(11,0),(3,0),(215,0),(7,0),(3,0),(1574898068387183,0),(5,0),(3,0),(2770044656788373,0),(2347857772226455,0),(3,0),(5,0),(2875607717892925,0),(3,0),(13,0),(3702548522290099,0),(3,0),(7,0),(17,0),(3,0),(4729141781612429,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(865707365073361,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(21816395867882659,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_333 : safe 951482285 946294272 3 333 17 :=
  scan_sound 951482285 946294272 3 333 [(3,0),(5,0),(2665,0),(3,0),(11,0),(7,0),(3,0),(3625327642035443,0),(326165475797797,0),(3,0),(5639882639933849,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 951482285 946294272 3 := block (n:=161) (join (join z_1_2_1_1_13_45 z_1_2_1_1_13_141) (join z_1_2_1_1_13_237 z_1_2_1_1_13_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_45 : safe 951482285 946294272 4 45 48 :=
  scan_sound 951482285 946294272 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_141 : safe 951482285 946294272 4 141 32 :=
  scan_sound 951482285 946294272 4 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(91463835041419705,0),(628043310854885305,0),(3,0),(694803737980728265,0),(68501955611353945,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 951482285 946294272 4 := block (n:=80) (join z_1_2_1_1_14_45 z_1_2_1_1_14_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_45 : safe 951482285 946294272 5 45 20 :=
  scan_sound 951482285 946294272 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 951482285 946294272 5 := block (n:=20) z_1_2_1_1_15_45 (by decide)
private lemma b_1_2_1_1_16 : barrier 951482285 946294272 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 951482285 946294272 [] := by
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

private lemma row_1_2_1_1 : certified 22127495 21506688 [43] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 6171306667 (by decide)) (takeCase (fun _ => quick 229308782977 (by decide)) (takeCase (fun _ => quick 70233310269571 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 126578193469167259 (by decide)) (capEnd (by decide))))))))

private lemma row_1_2_1_2 : certified 907227295 882286272 [43] := branch (takeCase (fun _ => quick 20107736081 (by decide)) (takeCase (fun _ => quick 855957013043 (by decide)) (takeCase (fun _ => quick 1687919469977 (by decide)) (takeCase (fun _ => quick 1103032329960203 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_3 : certified 37196319095 36174249216 [43] := branch (takeCase (fun _ => quick 1440061201321 (by decide)) (takeCase (fun _ => quick 29093189578363 (by decide)) (takeCase (fun _ => quick 167804140966897 (by decide)) (takeCase (fun _ => quick 66370146643146067 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_4 : certified 1525049082895 1483144729920 [43] := branch (takeCase (fun _ => quick 11999563199105 (by decide)) (takeCase (fun _ => quick 279551763079427 (by decide)) (takeCase (fun _ => quick 18319240999841417 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_5 : certified 62527012398695 60808934438784 [43] := branch (takeCase (fun _ => quick 1807600140612505 (by decide)) (takeCase (fun _ => quick 68094305655901771 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_6 : certified 2563607508346495 2493166312502208 [43] := branch (takeCase (fun _ => quick 43 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [41, 43] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_2_2_1 : certified 508932385 495549936 [43] := branch (takeCase (fun _ => quick 6237508463 (by decide)) (takeCase (fun _ => quick 756319687421 (by decide)) (takeCase (fun _ => quick 3792884157479 (by decide)) (takeCase (fun _ => quick 969663325490549 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_2_2 : certified 20866227785 20329346184 [43] := branch (takeCase (fun _ => quick 770605087927 (by decide)) (takeCase (fun _ => quick 29803722636565 (by decide)) (takeCase (fun _ => quick 276755229946639 (by decide)) (takeCase (fun _ => quick 32434678794652165 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_3 : certified 855515339185 833514992352 [43] := branch (takeCase (fun _ => quick 1158324122687 (by decide)) (takeCase (fun _ => quick 41334390065693 (by decide)) (takeCase (fun _ => quick 4536193874550839 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_4 : certified 35076128906585 34174126485240 [43] := branch (takeCase (fun _ => quick 294586330379911 (by decide)) (takeCase (fun _ => quick 7807293901930477 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5 : certified 1438121285169985 1401139197693648 [43] := branch (takeCase (fun _ => quick 34691653695250703 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [41, 43] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 11705444855 11398544640 [43] := branch (takeCase (fun _ => quick 62378614825 (by decide)) (takeCase (fun _ => quick 1042058266363 (by decide)) (takeCase (fun _ => quick 57624101918833 (by decide)) (takeCase (fun _ => quick 2255760954485971 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_2 : certified 479923239055 467611724160 [43] := branch (takeCase (fun _ => quick 1098609507329 (by decide)) (takeCase (fun _ => quick 104840173294211 (by decide)) (takeCase (fun _ => quick 6651798563343113 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 19676852801255 19172352084480 [43] := branch (takeCase (fun _ => quick 43429053637657 (by decide)) (takeCase (fun _ => quick 6139372899327691 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 806750964851455 786066706857600 [43] := branch (takeCase (fun _ => quick 1193251589804657 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [41, 43] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 269225231665 262167422832 [43] := branch (takeCase (fun _ => quick 1708541254463 (by decide)) (takeCase (fun _ => quick 260024460131549 (by decide)) (takeCase (fun _ => quick 797195199573431 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 11038234498265 10755106417608 [43] := branch (takeCase (fun _ => quick 183314665312519 (by decide)) (takeCase (fun _ => quick 6570130540324189 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 452567614428865 440965605203424 [43] := branch (takeCase (fun _ => quick 6643329125478095 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [41, 43] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6192180328295 6029851621248 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 253879393460095 247367484366912 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [41, 43] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 142420147550785 138686588184816 [43] := branch (takeCase (fun _ => quick 399092845640015 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [41, 43] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7_1 : certified 3275663393668055 3189791529146880 [43] := branch (takeCase (fun _ => quick 1648158516027913 (by decide)) (capEnd (by decide)))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [41, 43] := branch (takeCase row_1_2_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [41, 43] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 41, 43] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_45 : safe 18078163415 17982074880 1 45 48 :=
  scan_sound 18078163415 17982074880 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_141 : safe 18078163415 17982074880 1 141 48 :=
  scan_sound 18078163415 17982074880 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(221500539965,0),(329892788035,0),(3,0),(129973867943,0),(274620599653,0),(3,0),(7,0),(5,0),(3,0),(11,0),(414653843089,0),(3,0),(5,0),(7,0),(3,0),(13,0),(31279921117,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_237 : safe 18078163415 17982074880 1 237 48 :=
  scan_sound 18078163415 17982074880 1 237 [(3,0),(219630336173,0),(68160999859,0),(3,0),(5,0),(13,0),(3,0),(881931920153,0),(11,0),(3,0),(215,0),(7,0),(3,0),(214684762277,0),(5,0),(3,0),(788745261263,0),(166092646477,0),(3,0),(5,0),(18430637623,0),(3,0),(910949500667,0),(331525269433,0),(3,0),(7,0),(17,0),(3,0),(786958795655,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(455040783985,0),(3,0),(65,0),(982930648219,0),(3,0),(1037237264831,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(485456793001,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_333 : safe 18078163415 17982074880 1 333 22 :=
  scan_sound 18078163415 17982074880 1 333 [(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(116573063417,0),(406482987103,0),(3,0),(544083067235,0),(5,0),(3,0),(78896216453,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(526190692375,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 18078163415 17982074880 1 := block (n:=166) (join (join z_1_3_1_1_11_45 z_1_3_1_1_11_141) (join z_1_3_1_1_11_237 z_1_3_1_1_11_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_45 : safe 18078163415 17982074880 2 45 48 :=
  scan_sound 18078163415 17982074880 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_141 : safe 18078163415 17982074880 2 141 48 :=
  scan_sound 18078163415 17982074880 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(65,0),(96676474402051,0),(3,0),(95,0),(59308937677939,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(117089606415043,0),(3,0),(170429867300971,0),(141135901855675,0),(3,0),(45667644667987,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_237 : safe 18078163415 17982074880 2 237 48 :=
  scan_sound 18078163415 17982074880 2 237 [(3,0),(95,0),(87985441074403,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(46612636799875,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(195181371361507,0),(3,0),(5,0),(95,0),(3,0),(238443865302835,0),(66306660441019,0),(3,0),(7,0),(17,0),(3,0),(308856531759163,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(137308932710515,0),(3,0),(136119467095723,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(7193818515547,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_333 : safe 18078163415 17982074880 2 333 22 :=
  scan_sound 18078163415 17982074880 2 333 [(3,0),(5,0),(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(258533799751219,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 18078163415 17982074880 2 := block (n:=166) (join (join z_1_3_1_1_12_45 z_1_3_1_1_12_141) (join z_1_3_1_1_12_237 z_1_3_1_1_12_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_45 : safe 18078163415 17982074880 3 45 48 :=
  scan_sound 18078163415 17982074880 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_141 : safe 18078163415 17982074880 3 141 48 :=
  scan_sound 18078163415 17982074880 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(17647309963874237,0),(12097967915147971,0),(3,0),(1895246189125439,0),(16097133232644853,0),(3,0),(7,0),(5,0),(3,0),(11,0),(12622093370630761,0),(3,0),(5,0),(7,0),(3,0),(13,0),(11089364585485981,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_237 : safe 18078163415 17982074880 3 237 48 :=
  scan_sound 18078163415 17982074880 3 237 [(3,0),(65,0),(26319024714111763,0),(3,0),(5,0),(13,0),(3,0),(42504169013572865,0),(11,0),(3,0),(215,0),(7,0),(3,0),(39158646760929461,0),(5,0),(3,0),(16146130357383863,0),(65062017612665581,0),(3,0),(5,0),(58616632171088239,0),(3,0),(65,0),(21977544514591201,0),(3,0),(7,0),(17,0),(3,0),(54987305076821471,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(98402623063673611,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(6977796239948593,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_333 : safe 18078163415 17982074880 3 333 18 :=
  scan_sound 18078163415 17982074880 3 333 [(3,0),(5,0),(2665,0),(3,0),(11,0),(7,0),(3,0),(119239628407911329,0),(101493726154819303,0),(3,0),(29001910865392931,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 18078163415 17982074880 3 := block (n:=162) (join (join z_1_3_1_1_13_45 z_1_3_1_1_13_141) (join z_1_3_1_1_13_237 z_1_3_1_1_13_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_45 : safe 18078163415 17982074880 4 45 35 :=
  scan_sound 18078163415 17982074880 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 18078163415 17982074880 4 := block (n:=35) z_1_3_1_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_15_45 : safe 18078163415 17982074880 5 45 4 :=
  scan_sound 18078163415 17982074880 5 45 [(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_1_3_1_1_15 : barrier 18078163415 17982074880 5 := block (n:=4) z_1_3_1_1_15_45 (by decide)
private lemma b_1_3_1_1_16 : barrier 18078163415 17982074880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 18078163415 17982074880 [] := by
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

private lemma row_1_3_1_1 : certified 420422405 408683520 [43] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 7636009993 (by decide)) (takeCase (fun _ => quick 4420819778203 (by decide)) (takeCase (fun _ => quick 89934675107665 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_2 : certified 17237318605 16765754880 [43] := branch (takeCase (fun _ => quick 120271155659 (by decide)) (takeCase (fun _ => quick 5079779502305 (by decide)) (takeCase (fun _ => quick 37729103240483 (by decide)) (takeCase (fun _ => quick 576377007450857 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_3 : certified 706730062805 687405680640 [43] := branch (takeCase (fun _ => quick 2251444666579 (by decide)) (takeCase (fun _ => quick 59565704943097 (by decide)) (takeCase (fun _ => quick 5394015671622763 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4 : certified 28975932575005 28183642636800 [43] := branch (takeCase (fun _ => quick 117793720215707 (by decide)) (takeCase (fun _ => quick 460887440077649 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 1188013235575205 1155529357839360 [43] := branch (takeCase (fun _ => quick 7389722527595299 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [41, 43] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 9669715315 9416749440 [43] := branch (takeCase (fun _ => quick 43777045877 (by decide)) (takeCase (fun _ => quick 1832115949151 (by decide)) (takeCase (fun _ => quick 39111999992861 (by decide)) (takeCase (fun _ => quick 578173140819671 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 396458327915 386310935360 [43] := branch (takeCase (fun _ => quick 741051434349 (by decide)) (takeCase (fun _ => quick 108646071982471 (by decide)) (takeCase (fun _ => quick 2794891698116821 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 16254791444515 15838972558080 [43] := branch (takeCase (fun _ => quick 136302841436837 (by decide)) (takeCase (fun _ => quick 294901607149679 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 666446449225115 649398099089600 [43] := branch (takeCase (fun _ => quick 1440649176922909 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [41, 43] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 222403452245 216602265600 [43] := branch (takeCase (fun _ => quick 254030282323 (by decide)) (takeCase (fun _ => quick 53280997947001 (by decide)) (takeCase (fun _ => quick 700105942507 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 9118541542045 8885850086400 [43] := branch (takeCase (fun _ => quick 18876806621723 (by decide)) (takeCase (fun _ => quick 3025554330730961 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 373860203223845 364325010739200 [43] := branch (takeCase (fun _ => quick 3052307942830243 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [41, 43] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5115279401635 4981869137280 [43] := branch (takeCase (fun _ => quick 42888220815653 (by decide)) (takeCase (fun _ => quick 1059725692351343 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 209726455467035 204375250560320 [43] := branch (takeCase (fun _ => quick 15073979295645 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [41, 43] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 117651426237605 114583007185920 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [41, 43] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6_1 : certified 2705982803464915 2635409182304640 [43] := branch (takeCase (fun _ => quick 6230271080431061 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [41, 43] := branch (takeCase row_1_3_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [41, 43] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 41, 43] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 7988025695 7765043328 [43] := branch (takeCase (fun _ => quick 177563274961 (by decide)) (takeCase (fun _ => quick 4744417456627 (by decide)) (takeCase (fun _ => quick 2641739414617 (by decide)) (takeCase (fun _ => quick 17700927532742155 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 327509053495 318551658432 [43] := branch (takeCase (fun _ => quick 7563947708777 (by decide)) (takeCase (fun _ => quick 12680910398651 (by decide)) (takeCase (fun _ => quick 3602595589291697 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 13427871193295 13060802877696 [43] := branch (takeCase (fun _ => quick 173116799356993 (by decide)) (takeCase (fun _ => quick 18128775491098435 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 550542718925095 535493102867520 [43] := branch (takeCase (fun _ => quick 832225110452825 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [41, 43] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 183724590985 178919540016 [43] := branch (takeCase (fun _ => quick 2945888747159 (by decide)) (takeCase (fun _ => quick 327237451178261 (by decide)) (takeCase (fun _ => quick 2514901227757199 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 7532708230385 7339961129704 [43] := branch (takeCase (fun _ => quick 273696973824063 (by decide)) (takeCase (fun _ => quick 5031165877881877 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 308841037445785 300942666306912 [43] := branch (takeCase (fun _ => quick 4121869010835815 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [41, 43] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4225665592655 4115472963840 [43] := branch (takeCase (fun _ => quick 644907648193 (by decide)) (takeCase (fun _ => quick 589867553111491 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 173252289298855 168832378968960 [43] := branch (takeCase (fun _ => quick 741710951276249 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [41, 43] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 97190308631065 94656201711792 [43] := branch (takeCase (fun _ => quick 2406553387147751 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [41, 43] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_5_1 : certified 2235377098514495 2177092962914688 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [41, 43] := branch (takeCase row_1_4_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [41, 43] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 41, 43] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 151772488205 147535879680 [43] := branch (takeCase (fun _ => quick 135200612875 (by decide)) (takeCase (fun _ => quick 54180377858977 (by decide)) (takeCase (fun _ => quick 464980375316323 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6222672016405 6052483825920 [43] := branch (takeCase (fun _ => quick 1037728003859 (by decide)) (takeCase (fun _ => quick 902041280884409 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 255129552672605 248155349621760 [43] := branch (takeCase (fun _ => quick 1473508122557659 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [41, 43] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3490767228715 3399472560960 [43] := branch (takeCase (fun _ => quick 7838109117485 (by decide)) (takeCase (fun _ => quick 1218157959948359 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 143121456377315 139459314822240 [43] := branch (takeCase (fun _ => quick 220908147960805 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [41, 43] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 80287646260445 78194016230400 [43] := branch (takeCase (fun _ => quick 210315134234203 (by decide)) (takeCase (fun _ => quick 8476758091823761 (by decide)) (capEnd (by decide))))

private lemma row_1_5_3_2 : certified 3291793496678245 3207816427737600 [43] := branch (takeCase (fun _ => quick 13298148723657443 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [41, 43] := branch (takeCase row_1_5_3_1 (takeCase row_1_5_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_4_1 : certified 1846615863990235 1798468520627520 [43] := branch (takeCase (fun _ => quick 14037920828060765 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [41, 43] := branch (takeCase row_1_5_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [41, 43] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 41, 43] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2883677275895 2803181770368 [43] := branch (takeCase (fun _ => quick 109847918470441 (by decide)) (takeCase (fun _ => quick 1376309241056635 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 118230768311695 114997195008192 [43] := branch (takeCase (fun _ => quick 1269313667463425 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [41, 43] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 66324577345585 64589979958896 [43] := branch (takeCase (fun _ => quick 815423663787455 (by decide)) (takeCase (fun _ => quick 104121488016629645 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_2 : certified 2719307671168985 2649727034980424 [43] := branch (takeCase (fun _ => quick 6847521873308359 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [41, 43] := branch (takeCase row_1_6_2_1 (takeCase row_1_6_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_3_1 : certified 1525465278948455 1485686338295040 [43] := branch (takeCase (fun _ => quick 6004930347328921 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [41, 43] := branch (takeCase row_1_6_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [41, 43] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 41, 43] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 54789868242005 53260453693440 [43] := branch (takeCase (fun _ => quick 168008788815187 (by decide)) (takeCase (fun _ => quick 14676790589117305 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_2 : certified 2246384597922205 2184946707471360 [43] := branch (takeCase (fun _ => quick 17894141895651611 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [41, 43] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2_1 : certified 1260166969566115 1227209620519680 [43] := branch (takeCase (fun _ => quick 6067186524312101 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [41, 43] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [41, 43] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 41, 43] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1041007496598095 1011948620231808 [43] := branch (takeCase (fun _ => quick 1399050241530817 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [41, 43] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [41, 43] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 41, 43] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [41, 43] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 41, 43] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [41, 43] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 41, 43] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_1_12 : certified 143865469739300465 130831504104799736 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 41, 43] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (takeCase row_1_12 (capEnd (by decide))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_45 : safe 651014195 649313280 1 45 48 :=
  scan_sound 651014195 649313280 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_141 : safe 651014195 649313280 1 141 48 :=
  scan_sound 651014195 649313280 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_237 : safe 651014195 649313280 1 237 48 :=
  scan_sound 651014195 649313280 1 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_333 : safe 651014195 649313280 1 333 48 :=
  scan_sound 651014195 649313280 1 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(3600805529,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(23457626947,0),(3,0),(33803717879,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(21593694701,0),(51068334235,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_429 : safe 651014195 649313280 1 429 48 :=
  scan_sound 651014195 649313280 1 429 [(3,0),(538657865,0),(22444869655,0),(3,0),(19,0),(40731243601,0),(3,0),(28838229701,0),(5,0),(3,0),(34840717991,0),(11,0),(3,0),(5,0),(3729287983,0),(3,0),(16526571395,0),(2188801897,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(22060858361,0),(13,0),(3,0),(5,0),(50297045761,0),(3,0),(205,0),(17,0),(3,0),(7,0),(62149754941,0),(3,0),(36356314769,0),(5,0),(3,0),(52356272051,0),(7,0),(3,0),(5,0),(11,0),(3,0),(62692941167,0),(54321759253,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_525 : safe 651014195 649313280 1 525 48 :=
  scan_sound 651014195 649313280 1 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(42649619923,0),(3,0),(5,0),(5180201581,0),(3,0),(19,0),(7,0),(3,0),(58515074531,0),(13,0),(3,0),(69173603453,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(33498656551,0),(3,0),(7,0),(11,0),(3,0),(34350054485,0),(19,0),(3,0),(34874965943,0),(5,0),(3,0),(33432966641,0),(215,0),(3,0),(5,0),(95,0),(3,0),(13,0),(43015627099,0),(3,0),(42382318799,0),(55203533941,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_621 : safe 651014195 649313280 1 621 48 :=
  scan_sound 651014195 649313280 1 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(19937467153,0),(3,0),(5,0),(7,0),(3,0),(79035860327,0),(115,0),(3,0),(33871823009,0),(11,0),(3,0),(28558597187,0),(5,0),(3,0),(55313165021,0),(66036191371,0),(3,0),(5,0),(23,0),(3,0),(11,0),(71622003847,0),(3,0),(47304102299,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(38931686653,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(62863736251,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_717 : safe 651014195 649313280 1 717 24 :=
  scan_sound 651014195 649313280 1 717 [(3,0),(38711668841,0),(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(37588195987,0),(3,0),(11,0),(84569188141,0),(3,0),(18379279361,0),(5,0),(3,0),(7,0),(8880417673,0),(3,0),(5,0),(14312982763,0),(3,0),(59648383199,0),(7,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 651014195 649313280 1 := block (n:=360) (join (join (join z_2_1_1_1_11_45 z_2_1_1_1_11_141) (join z_2_1_1_1_11_237 z_2_1_1_1_11_333)) (join (join z_2_1_1_1_11_429 z_2_1_1_1_11_525) (join z_2_1_1_1_11_621 z_2_1_1_1_11_717))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_45 : safe 651014195 649313280 2 45 48 :=
  scan_sound 651014195 649313280 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_141 : safe 651014195 649313280 2 141 48 :=
  scan_sound 651014195 649313280 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_237 : safe 651014195 649313280 2 237 48 :=
  scan_sound 651014195 649313280 2 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_333 : safe 651014195 649313280 2 333 48 :=
  scan_sound 651014195 649313280 2 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(7444724206567,0),(5,0),(3,0),(18475185015295,0),(17,0),(3,0),(5,0),(15489302425615,0),(3,0),(1347938520583,0),(13,0),(3,0),(11,0),(5498913498583,0),(3,0),(7,0),(5,0),(3,0),(65,0),(18822573521215,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_429 : safe 651014195 649313280 2 429 48 :=
  scan_sound 651014195 649313280 2 429 [(3,0),(9278067633031,0),(16177652618311,0),(3,0),(19,0),(13582399870519,0),(3,0),(24845626183039,0),(5,0),(3,0),(19513820474983,0),(11,0),(3,0),(5,0),(7461110770999,0),(3,0),(16381544252047,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(215,0),(13,0),(3,0),(5,0),(18363559877335,0),(3,0),(3314163579295,0),(17,0),(3,0),(7,0),(3060417672463,0),(3,0),(65,0),(5,0),(3,0),(215,0),(7,0),(3,0),(5,0),(11,0),(3,0),(19330374337975,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_525 : safe 651014195 649313280 2 525 48 :=
  scan_sound 651014195 649313280 2 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(1588665661615,0),(3,0),(5,0),(8323864563247,0),(3,0),(19,0),(7,0),(3,0),(28012760394319,0),(13,0),(3,0),(6893751405199,0),(5,0),(3,0),(35729974256407,0),(27046846138495,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(5184659135455,0),(19,0),(3,0),(39798248400775,0),(5,0),(3,0),(3841543204087,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(26752371541183,0),(3,0),(8692125644407,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_621 : safe 651014195 649313280 2 621 48 :=
  scan_sound 651014195 649313280 2 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(47583071180983,0),(3,0),(5,0),(7,0),(3,0),(31812044306407,0),(50184281106031,0),(3,0),(34014389341591,0),(11,0),(3,0),(16055,0),(5,0),(3,0),(65,0),(24549021265567,0),(3,0),(5,0),(23,0),(3,0),(11,0),(21635367895591,0),(3,0),(35832980661055,0),(7,0),(3,0),(45508365510175,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(61544570745583,0),(19,0),(3,0),(7,0),(34193012992639,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_717 : safe 651014195 649313280 2 717 24 :=
  scan_sound 651014195 649313280 2 717 [(3,0),(21919263055687,0),(7,0),(3,0),(5,0),(63992539285495,0),(3,0),(17,0),(95,0),(3,0),(11,0),(11430874600111,0),(3,0),(14518793772247,0),(5,0),(3,0),(7,0),(29259181651207,0),(3,0),(5,0),(65,0),(3,0),(74764084512919,0),(7,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 651014195 649313280 2 := block (n:=360) (join (join (join z_2_1_1_1_12_45 z_2_1_1_1_12_141) (join z_2_1_1_1_12_237 z_2_1_1_1_12_333)) (join (join z_2_1_1_1_12_429 z_2_1_1_1_12_525) (join z_2_1_1_1_12_621 z_2_1_1_1_12_717))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_45 : safe 651014195 649313280 3 45 48 :=
  scan_sound 651014195 649313280 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_141 : safe 651014195 649313280 3 141 48 :=
  scan_sound 651014195 649313280 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_237 : safe 651014195 649313280 3 237 48 :=
  scan_sound 651014195 649313280 3 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_333 : safe 651014195 649313280 3 333 48 :=
  scan_sound 651014195 649313280 3 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(5837428972485017,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(7557762628927243,0),(3,0),(205,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(205,0),(65,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_429 : safe 651014195 649313280 3 429 48 :=
  scan_sound 651014195 649313280 3 429 [(3,0),(6113357960617385,0),(4603118929526647,0),(3,0),(19,0),(790386634615681,0),(3,0),(1627045872058637,0),(5,0),(3,0),(6472380418161191,0),(11,0),(3,0),(5,0),(6869489173048063,0),(3,0),(4839342814205387,0),(65,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(14180153421041081,0),(13,0),(3,0),(5,0),(13371865277453713,0),(3,0),(205,0),(17,0),(3,0),(7,0),(65,0),(3,0),(15238666547308097,0),(5,0),(3,0),(11394622800223451,0),(7,0),(3,0),(5,0),(11,0),(3,0),(14257129985168831,0),(14614780015891837,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_525 : safe 651014195 649313280 3 525 48 :=
  scan_sound 651014195 649313280 3 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(7960329158546053,0),(3,0),(19,0),(7,0),(3,0),(10061589840656363,0),(13,0),(3,0),(8604153619490357,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(845,0),(3,0),(7,0),(11,0),(3,0),(23922971983332413,0),(19,0),(3,0),(65,0),(5,0),(3,0),(6824696939513441,0),(215,0),(3,0),(5,0),(95,0),(3,0),(13,0),(26065510988563027,0),(3,0),(19287706263881183,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_621 : safe 651014195 649313280 3 621 48 :=
  scan_sound 651014195 649313280 3 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(22988188698876865,0),(3,0),(5,0),(7,0),(3,0),(748893973508711,0),(115,0),(3,0),(205,0),(11,0),(3,0),(31410980212701707,0),(5,0),(3,0),(18023373665314901,0),(21596601377960803,0),(3,0),(5,0),(23,0),(3,0),(11,0),(4604193456047047,0),(3,0),(27324738098393363,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(26282540451361717,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(7154553405536371,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_717 : safe 651014195 649313280 3 717 24 :=
  scan_sound 651014195 649313280 3 717 [(3,0),(4323493725696521,0),(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(65,0),(3,0),(11,0),(27015209412990661,0),(3,0),(30426339332718737,0),(5,0),(3,0),(7,0),(43232252895816553,0),(3,0),(5,0),(55219744853733763,0),(3,0),(46031642066072591,0),(7,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 651014195 649313280 3 := block (n:=360) (join (join (join z_2_1_1_1_13_45 z_2_1_1_1_13_141) (join z_2_1_1_1_13_237 z_2_1_1_1_13_333)) (join (join z_2_1_1_1_13_429 z_2_1_1_1_13_525) (join z_2_1_1_1_13_621 z_2_1_1_1_13_717))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_45 : safe 651014195 649313280 4 45 48 :=
  scan_sound 651014195 649313280 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_141 : safe 651014195 649313280 4 141 40 :=
  scan_sound 651014195 649313280 4 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 651014195 649313280 4 := block (n:=88) (join z_2_1_1_1_14_45 z_2_1_1_1_14_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_45 : safe 651014195 649313280 5 45 23 :=
  scan_sound 651014195 649313280 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 651014195 649313280 5 := block (n:=23) z_2_1_1_1_15_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_16_45 : safe 651014195 649313280 6 45 2 :=
  scan_sound 651014195 649313280 6 45 [(3,0),(0,0)] (by decide)
private lemma b_2_1_1_1_16 : barrier 651014195 649313280 6 := block (n:=2) z_2_1_1_1_16_45 (by decide)
private lemma row_2_1_1_1_1 : certified 651014195 649313280 [] := by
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
private lemma z_2_1_1_1_21_45 : safe 27993610385 27935228160 1 45 48 :=
  scan_sound 27993610385 27935228160 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_141 : safe 27993610385 27935228160 1 141 48 :=
  scan_sound 27993610385 27935228160 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_237 : safe 27993610385 27935228160 1 237 48 :=
  scan_sound 27993610385 27935228160 1 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_333 : safe 27993610385 27935228160 1 333 48 :=
  scan_sound 27993610385 27935228160 1 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_429 : safe 27993610385 27935228160 1 429 48 :=
  scan_sound 27993610385 27935228160 1 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(694094937707,0),(13,0),(3,0),(5,0),(330628786051,0),(3,0),(205,0),(17,0),(3,0),(7,0),(2440694322487,0),(3,0),(129152545331,0),(5,0),(3,0),(1362817240217,0),(7,0),(3,0),(5,0),(11,0),(3,0),(2626893350861,0),(2224729137343,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_525 : safe 27993610385 27935228160 1 525 48 :=
  scan_sound 27993610385 27935228160 1 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(110662374649,0),(3,0),(5,0),(1912052113351,0),(3,0),(19,0),(7,0),(3,0),(777086468393,0),(13,0),(3,0),(2333098294775,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(1031672318197,0),(3,0),(7,0),(11,0),(3,0),(1176416360831,0),(19,0),(3,0),(2875562541221,0),(5,0),(3,0),(2697335752787,0),(215,0),(3,0),(5,0),(95,0),(3,0),(13,0),(639307165585,0),(3,0),(1751412612077,0),(3456996344287,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_621 : safe 27993610385 27935228160 1 621 48 :=
  scan_sound 27993610385 27935228160 1 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(3155,0),(3,0),(5,0),(7,0),(3,0),(2118698037173,0),(115,0),(3,0),(1713207216227,0),(11,0),(3,0),(495746036297,0),(5,0),(3,0),(1205475581207,0),(1394898191137,0),(3,0),(5,0),(23,0),(3,0),(11,0),(3153115731733,0),(3,0),(3640852043345,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(2526861164407,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(1991222779057,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_717 : safe 27993610385 27935228160 1 717 48 :=
  scan_sound 27993610385 27935228160 1 717 [(3,0),(3780134183867,0),(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(1824483394873,0),(3,0),(11,0),(1807417305607,0),(3,0),(3751874572931,0),(5,0),(3,0),(7,0),(3409210512667,0),(3,0),(5,0),(471493245505,0),(3,0),(3292227677213,0),(7,0),(3,0),(13,0),(2469180387637,0),(3,0),(215,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(4124528629399,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(3771066325037,0),(1170920512543,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_813 : safe 27993610385 27935228160 1 813 48 :=
  scan_sound 27993610385 27935228160 1 813 [(3,0),(5,0),(19,0),(3,0),(3545028524801,0),(3083475983347,0),(3,0),(115,0),(382113241177,0),(3,0),(7,0),(5,0),(3,0),(3372122082467,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(2621978664289,0),(3,0),(65,0),(215,0),(3,0),(4211218255595,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(1432153870057,0),(3,0),(2044209081605,0),(65,0),(3,0),(2005513579187,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(420153001279,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_909 : safe 27993610385 27935228160 1 909 25 :=
  scan_sound 27993610385 27935228160 1 909 [(3,0),(95,0),(11,0),(3,0),(7,0),(115,0),(3,0),(13,0),(5,0),(3,0),(4259130361877,0),(7,0),(3,0),(5,0),(4827896498605,0),(3,0),(5133892674473,0),(23,0),(3,0),(3957254060663,0),(13,0),(3,0),(2274306083933,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 27993610385 27935228160 1 := block (n:=457) (join (join (join z_2_1_1_1_21_45 z_2_1_1_1_21_141) (join z_2_1_1_1_21_237 (join z_2_1_1_1_21_333 z_2_1_1_1_21_429))) (join (join z_2_1_1_1_21_525 z_2_1_1_1_21_621) (join z_2_1_1_1_21_717 (join z_2_1_1_1_21_813 z_2_1_1_1_21_909)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_45 : safe 27993610385 27935228160 2 45 48 :=
  scan_sound 27993610385 27935228160 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_141 : safe 27993610385 27935228160 2 141 48 :=
  scan_sound 27993610385 27935228160 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_237 : safe 27993610385 27935228160 2 237 48 :=
  scan_sound 27993610385 27935228160 2 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_333 : safe 27993610385 27935228160 2 333 48 :=
  scan_sound 27993610385 27935228160 2 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_429 : safe 27993610385 27935228160 2 429 48 :=
  scan_sound 27993610385 27935228160 2 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(786970932190213,0),(3,0),(231332718426973,0),(17,0),(3,0),(7,0),(1205873039273389,0),(3,0),(65,0),(5,0),(3,0),(215,0),(7,0),(3,0),(5,0),(11,0),(3,0),(424730267082661,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_525 : safe 27993610385 27935228160 2 525 48 :=
  scan_sound 27993610385 27935228160 2 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(1016851411670413,0),(3,0),(5,0),(316652289199885,0),(3,0),(19,0),(7,0),(3,0),(1262610906357613,0),(13,0),(3,0),(317317612155181,0),(5,0),(3,0),(759809592648901,0),(228059475931645,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(1179235673764381,0),(19,0),(3,0),(1088221370079253,0),(5,0),(3,0),(1337984473388389,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(1469057590967485,0),(3,0),(388281465781477,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_621 : safe 27993610385 27935228160 2 621 48 :=
  scan_sound 27993610385 27935228160 2 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(3155,0),(3,0),(5,0),(7,0),(3,0),(2277990437083957,0),(2252165818904269,0),(3,0),(337940776374853,0),(11,0),(3,0),(16055,0),(5,0),(3,0),(65,0),(302119498184029,0),(3,0),(5,0),(23,0),(3,0),(11,0),(872107798902517,0),(3,0),(1002069080719165,0),(7,0),(3,0),(2192845927901917,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(393918280861261,0),(19,0),(3,0),(7,0),(734844658971133,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_717 : safe 27993610385 27935228160 2 717 48 :=
  scan_sound 27993610385 27935228160 2 717 [(3,0),(1612120372860757,0),(7,0),(3,0),(5,0),(1533507565939813,0),(3,0),(17,0),(95,0),(3,0),(11,0),(625153810704781,0),(3,0),(1006799801282053,0),(5,0),(3,0),(7,0),(2323072372763797,0),(3,0),(5,0),(65,0),(3,0),(1678392662846533,0),(7,0),(3,0),(13,0),(1398062542635061,0),(3,0),(985170466568317,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(856332924600301,0),(3,0),(7,0),(13,0),(3,0),(3226933441529485,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(1069548520329949,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_813 : safe 27993610385 27935228160 2 813 48 :=
  scan_sound 27993610385 27935228160 2 813 [(3,0),(5,0),(19,0),(3,0),(2959023101792797,0),(215,0),(3,0),(2867098494766333,0),(2863223928924493,0),(3,0),(7,0),(5,0),(3,0),(2970645384726469,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(215,0),(3,0),(2199542647865221,0),(2914983203535421,0),(3,0),(3002645420922613,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(1722870211380973,0),(3,0),(95,0),(4223393203983277,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(4266469635311773,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_909 : safe 27993610385 27935228160 2 909 25 :=
  scan_sound 27993610385 27935228160 2 909 [(3,0),(171481205263573,0),(11,0),(3,0),(7,0),(1235,0),(3,0),(13,0),(5,0),(3,0),(1401459531953653,0),(7,0),(3,0),(5,0),(3114238811541349,0),(3,0),(40116732578413,0),(23,0),(3,0),(3039464053160749,0),(13,0),(3,0),(2448115826441413,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 27993610385 27935228160 2 := block (n:=457) (join (join (join z_2_1_1_1_22_45 z_2_1_1_1_22_141) (join z_2_1_1_1_22_237 (join z_2_1_1_1_22_333 z_2_1_1_1_22_429))) (join (join z_2_1_1_1_22_525 z_2_1_1_1_22_621) (join z_2_1_1_1_22_717 (join z_2_1_1_1_22_813 z_2_1_1_1_22_909)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_45 : safe 27993610385 27935228160 3 45 48 :=
  scan_sound 27993610385 27935228160 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_141 : safe 27993610385 27935228160 3 141 48 :=
  scan_sound 27993610385 27935228160 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_237 : safe 27993610385 27935228160 3 237 47 :=
  scan_sound 27993610385 27935228160 3 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 27993610385 27935228160 3 := block (n:=143) (join z_2_1_1_1_23_45 (join z_2_1_1_1_23_141 z_2_1_1_1_23_237)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_45 : safe 27993610385 27935228160 4 45 30 :=
  scan_sound 27993610385 27935228160 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 27993610385 27935228160 4 := block (n:=30) z_2_1_1_1_24_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_25_45 : safe 27993610385 27935228160 5 45 2 :=
  scan_sound 27993610385 27935228160 5 45 [(3,0),(0,0)] (by decide)
private lemma b_2_1_1_1_25 : barrier 27993610385 27935228160 5 := block (n:=2) z_2_1_1_1_25_45 (by decide)
private lemma b_2_1_1_1_26 : barrier 27993610385 27935228160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 27993610385 27935228160 [] := by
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

private lemma row_2_1_1_1 : certified 15139865 14757120 [43] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 51029333791 (by decide)) (takeCase (fun _ => quick 9680002718941 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 16134806002727365 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_45 : safe 26691581995 26637304320 1 45 48 :=
  scan_sound 26691581995 26637304320 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_141 : safe 26691581995 26637304320 1 141 48 :=
  scan_sound 26691581995 26637304320 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_237 : safe 26691581995 26637304320 1 237 48 :=
  scan_sound 26691581995 26637304320 1 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_333 : safe 26691581995 26637304320 1 333 48 :=
  scan_sound 26691581995 26637304320 1 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_429 : safe 26691581995 26637304320 1 429 48 :=
  scan_sound 26691581995 26637304320 1 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(205,0),(17,0),(3,0),(7,0),(721831270901,0),(3,0),(2401432776745,0),(5,0),(3,0),(216351259771,0),(7,0),(3,0),(5,0),(11,0),(3,0),(84552056791,0),(1724536605197,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_525 : safe 26691581995 26637304320 1 525 48 :=
  scan_sound 26691581995 26637304320 1 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(413462009243,0),(3,0),(5,0),(696317481125,0),(3,0),(19,0),(7,0),(3,0),(2773424321323,0),(13,0),(3,0),(2574278140981,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(1286131999439,0),(3,0),(7,0),(11,0),(3,0),(1078913232973,0),(19,0),(3,0),(1021747553503,0),(5,0),(3,0),(2822138200201,0),(215,0),(3,0),(5,0),(95,0),(3,0),(13,0),(2080010919395,0),(3,0),(2547292892215,0),(1482314636141,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_621 : safe 26691581995 26637304320 1 621 48 :=
  scan_sound 26691581995 26637304320 1 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(3343372460201,0),(3,0),(5,0),(7,0),(3,0),(3311576133391,0),(115,0),(3,0),(1556300221369,0),(11,0),(3,0),(2812171470475,0),(5,0),(3,0),(647304956821,0),(493711222163,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1786249211183,0),(3,0),(2787362020387,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(2298924906677,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(411625502531,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_717 : safe 26691581995 26637304320 1 717 48 :=
  scan_sound 26691581995 26637304320 1 717 [(3,0),(2879279822401,0),(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(2309667119195,0),(3,0),(11,0),(2746279284581,0),(3,0),(1992447301657,0),(5,0),(3,0),(7,0),(1551098272865,0),(3,0),(5,0),(3131890969331,0),(3,0),(2968276263367,0),(7,0),(3,0),(13,0),(816097613711,0),(3,0),(215,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(381538150421,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(83966997751,0),(3934062382637,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_813 : safe 26691581995 26637304320 1 813 48 :=
  scan_sound 26691581995 26637304320 1 813 [(3,0),(5,0),(19,0),(3,0),(1843643971891,0),(3339190221161,0),(3,0),(115,0),(3163257221051,0),(3,0),(7,0),(5,0),(3,0),(3324683443321,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(3583930841171,0),(3,0),(65,0),(215,0),(3,0),(548072775889,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(4258462308971,0),(3,0),(2366921222143,0),(65,0),(3,0),(956461113769,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(1895939981,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_909 : safe 26691581995 26637304320 1 909 38 :=
  scan_sound 26691581995 26637304320 1 909 [(3,0),(95,0),(11,0),(3,0),(7,0),(115,0),(3,0),(13,0),(5,0),(3,0),(4784913073711,0),(7,0),(3,0),(5,0),(1209059474807,0),(3,0),(4769208546475,0),(23,0),(3,0),(1468662167989,0),(13,0),(3,0),(3361872564871,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(2100169825529,0),(3,0),(2348904289741,0),(7,0),(3,0),(2017285227103,0),(11,0),(3,0),(205,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 26691581995 26637304320 1 := block (n:=470) (join (join (join z_2_1_1_2_11_45 z_2_1_1_2_11_141) (join z_2_1_1_2_11_237 (join z_2_1_1_2_11_333 z_2_1_1_2_11_429))) (join (join z_2_1_1_2_11_525 z_2_1_1_2_11_621) (join z_2_1_1_2_11_717 (join z_2_1_1_2_11_813 z_2_1_1_2_11_909)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_45 : safe 26691581995 26637304320 2 45 48 :=
  scan_sound 26691581995 26637304320 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_141 : safe 26691581995 26637304320 2 141 48 :=
  scan_sound 26691581995 26637304320 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_237 : safe 26691581995 26637304320 2 237 48 :=
  scan_sound 26691581995 26637304320 2 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_333 : safe 26691581995 26637304320 2 333 48 :=
  scan_sound 26691581995 26637304320 2 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_429 : safe 26691581995 26637304320 2 429 48 :=
  scan_sound 26691581995 26637304320 2 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(888878095872119,0),(3,0),(65,0),(5,0),(3,0),(215,0),(7,0),(3,0),(5,0),(11,0),(3,0),(1369088950646495,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_525 : safe 26691581995 26637304320 2 525 48 :=
  scan_sound 26691581995 26637304320 2 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(1254668364291863,0),(3,0),(5,0),(841501610133143,0),(3,0),(19,0),(7,0),(3,0),(1218745733919671,0),(13,0),(3,0),(1116141622668791,0),(5,0),(3,0),(1634344696115519,0),(545623761966695,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(610364854359239,0),(19,0),(3,0),(1305767905887791,0),(5,0),(3,0),(1700966466208799,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(929279552893607,0),(3,0),(2018324929136543,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_621 : safe 26691581995 26637304320 2 621 48 :=
  scan_sound 26691581995 26637304320 2 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(136616187018719,0),(3,0),(5,0),(7,0),(3,0),(1679992539484559,0),(1023390323150039,0),(3,0),(2074165939042751,0),(11,0),(3,0),(16055,0),(5,0),(3,0),(65,0),(925451721057671,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1511766518533583,0),(3,0),(1167554339759399,0),(7,0),(3,0),(2355055124410631,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(883341784834391,0),(19,0),(3,0),(7,0),(2381092457407079,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_717 : safe 26691581995 26637304320 2 717 48 :=
  scan_sound 26691581995 26637304320 2 717 [(3,0),(1992332660202479,0),(7,0),(3,0),(5,0),(460523944707359,0),(3,0),(17,0),(95,0),(3,0),(11,0),(2173797713432855,0),(3,0),(521457246989567,0),(5,0),(3,0),(7,0),(1476889973877167,0),(3,0),(5,0),(65,0),(3,0),(752688419163839,0),(7,0),(3,0),(13,0),(2359476053563535,0),(3,0),(529692828873959,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(977307597309239,0),(3,0),(7,0),(13,0),(3,0),(1398482528869655,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(1297432098605063,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_813 : safe 26691581995 26637304320 2 813 48 :=
  scan_sound 26691581995 26637304320 2 813 [(3,0),(5,0),(19,0),(3,0),(600027673729991,0),(215,0),(3,0),(3228394676531303,0),(1831413379532375,0),(3,0),(7,0),(5,0),(3,0),(2889986819039807,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(215,0),(3,0),(952298195415935,0),(2834350009809191,0),(3,0),(1879497875535311,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(1910325978866231,0),(3,0),(95,0),(283441277309303,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(2865192860055623,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_909 : safe 26691581995 26637304320 2 909 38 :=
  scan_sound 26691581995 26637304320 2 909 [(3,0),(1380005134579823,0),(11,0),(3,0),(7,0),(1235,0),(3,0),(13,0),(5,0),(3,0),(1813595056376783,0),(7,0),(3,0),(5,0),(4677511587804191,0),(3,0),(3060545059176119,0),(23,0),(3,0),(1858428318140663,0),(13,0),(3,0),(169057612780607,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(456698379776831,0),(3,0),(65,0),(7,0),(3,0),(3120416243268911,0),(11,0),(3,0),(1756033192928543,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 26691581995 26637304320 2 := block (n:=470) (join (join (join z_2_1_1_2_12_45 z_2_1_1_2_12_141) (join z_2_1_1_2_12_237 (join z_2_1_1_2_12_333 z_2_1_1_2_12_429))) (join (join z_2_1_1_2_12_525 z_2_1_1_2_12_621) (join z_2_1_1_2_12_717 (join z_2_1_1_2_12_813 z_2_1_1_2_12_909)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_45 : safe 26691581995 26637304320 3 45 48 :=
  scan_sound 26691581995 26637304320 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_141 : safe 26691581995 26637304320 3 141 48 :=
  scan_sound 26691581995 26637304320 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_237 : safe 26691581995 26637304320 3 237 48 :=
  scan_sound 26691581995 26637304320 3 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_333 : safe 26691581995 26637304320 3 333 1 :=
  scan_sound 26691581995 26637304320 3 333 [(3,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 26691581995 26637304320 3 := block (n:=145) (join (join z_2_1_1_2_13_45 z_2_1_1_2_13_141) (join z_2_1_1_2_13_237 z_2_1_1_2_13_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_45 : safe 26691581995 26637304320 4 45 30 :=
  scan_sound 26691581995 26637304320 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 26691581995 26637304320 4 := block (n:=30) z_2_1_1_2_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_15_45 : safe 26691581995 26637304320 5 45 2 :=
  scan_sound 26691581995 26637304320 5 45 [(3,0),(0,0)] (by decide)
private lemma b_2_1_1_2_15 : barrier 26691581995 26637304320 5 := block (n:=2) z_2_1_1_2_15_45 (by decide)
private lemma b_2_1_1_2_16 : barrier 26691581995 26637304320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 26691581995 26637304320 [] := by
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

private lemma row_2_1_1_2 : certified 620734465 605393280 [43] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 153272859821 (by decide)) (takeCase (fun _ => quick 9576062738951 (by decide)) (takeCase (fun _ => quick 189749997100181 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_3 : certified 25450113065 24821475840 [43] := branch (takeCase (fun _ => quick 217759336951 (by decide)) (takeCase (fun _ => quick 2270745395557 (by decide)) (takeCase (fun _ => quick 203212200731311 (by decide)) (takeCase (fun _ => quick 1521999070985101 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_4 : certified 1043454635665 1017680860800 [43] := branch (takeCase (fun _ => quick 3063192971039 (by decide)) (takeCase (fun _ => quick 271171951564253 (by decide)) (takeCase (fun _ => quick 1928776471496471 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_5 : certified 42781640062265 41724915644160 [43] := branch (takeCase (fun _ => quick 313321659715591 (by decide)) (takeCase (fun _ => quick 7130602962871957 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6 : certified 1754047242552865 1710721541761920 [43] := branch (takeCase (fun _ => quick 215 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [41, 43] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_45 : safe 14973326485 14961260160 1 45 48 :=
  scan_sound 14973326485 14961260160 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_141 : safe 14973326485 14961260160 1 141 48 :=
  scan_sound 14973326485 14961260160 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_237 : safe 14973326485 14961260160 1 237 48 :=
  scan_sound 14973326485 14961260160 1 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_333 : safe 14973326485 14961260160 1 333 48 :=
  scan_sound 14973326485 14961260160 1 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_429 : safe 14973326485 14961260160 1 429 48 :=
  scan_sound 14973326485 14961260160 1 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_525 : safe 14973326485 14961260160 1 525 48 :=
  scan_sound 14973326485 14961260160 1 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_621 : safe 14973326485 14961260160 1 621 48 :=
  scan_sound 14973326485 14961260160 1 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_717 : safe 14973326485 14961260160 1 717 48 :=
  scan_sound 14973326485 14961260160 1 717 [(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_813 : safe 14973326485 14961260160 1 813 48 :=
  scan_sound 14973326485 14961260160 1 813 [(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_909 : safe 14973326485 14961260160 1 909 48 :=
  scan_sound 14973326485 14961260160 1 909 [(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1005 : safe 14973326485 14961260160 1 1005 48 :=
  scan_sound 14973326485 14961260160 1 1005 [(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1101 : safe 14973326485 14961260160 1 1101 48 :=
  scan_sound 14973326485 14961260160 1 1101 [(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1197 : safe 14973326485 14961260160 1 1197 48 :=
  scan_sound 14973326485 14961260160 1 1197 [(3,0),(11,0),(0,0),(3,0),(5,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(967070289617,0),(3,0),(7,0),(5,0),(3,0),(629647136467,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(3222822104773,0),(3699598252367,0),(3,0),(1745231879227,0),(5,0),(3,0),(215,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1293 : safe 14973326485 14961260160 1 1293 48 :=
  scan_sound 14973326485 14961260160 1 1293 [(3,0),(5,0),(228232761761,0),(3,0),(1274304066349,0),(676974925943,0),(3,0),(3437188984099,0),(7,0),(3,0),(13,0),(5,0),(3,0),(952044597607,0),(3937899099977,0),(3,0),(5,0),(3824819953439,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(1324264180321,0),(29,0),(3,0),(95,0),(37,0),(3,0),(934594132837,0),(5,0),(3,0),(7,0),(3764192665181,0),(3,0),(5,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1389 : safe 14973326485 14961260160 1 1389 48 :=
  scan_sound 14973326485 14961260160 1 1389 [(3,0),(13,0),(7,0),(3,0),(11,0),(204615558167,0),(3,0),(23,0),(5,0),(3,0),(4156440092977,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(2153988560063,0),(3,0),(487353620011,0),(65,0),(3,0),(2259515969497,0),(5,0),(3,0),(1885235492527,0),(11,0),(3,0),(5,0),(3892272905447,0),(3,0),(139722554899,0),(3442844676245,0),(3,0),(31,0),(2478310960907,0),(3,0),(7,0),(5,0),(3,0),(13,0),(115,0),(3,0),(5,0),(7,0),(3,0),(1235,0),(2997300580595,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1485 : safe 14973326485 14961260160 1 1485 48 :=
  scan_sound 14973326485 14961260160 1 1485 [(3,0),(1117154635903,0),(1170266208737,0),(3,0),(3380591687533,0),(5,0),(3,0),(2313887392867,0),(19,0),(3,0),(5,0),(11,0),(3,0),(141873794215,0),(17,0),(3,0),(37,0),(7,0),(3,0),(2875371736267,0),(5,0),(3,0),(11,0),(4466148464963,0),(3,0),(5,0),(29,0),(3,0),(23,0),(3292295843975,0),(3,0),(7,0),(3543599345717,0),(3,0),(4544820684193,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(981478006319,0),(3,0),(2044715957275,0),(11,0),(3,0),(19,0),(4364265209747,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1581 : safe 14973326485 14961260160 1 1581 48 :=
  scan_sound 14973326485 14961260160 1 1581 [(3,0),(461918516767,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(3154969325957,0),(3,0),(2038596691057,0),(7,0),(3,0),(3981058433095,0),(115,0),(3,0),(4309080614389,0),(5,0),(3,0),(1194916071787,0),(2810926594541,0),(3,0),(5,0),(1166551851491,0),(3,0),(7,0),(23,0),(3,0),(65,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(3680065725689,0),(3,0),(11,0),(65,0),(3,0),(642517695163,0),(928362109757,0),(3,0),(7,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1677 : safe 14973326485 14961260160 1 1677 48 :=
  scan_sound 14973326485 14961260160 1 1677 [(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(1346870660645,0),(3,0),(4793094268177,0),(4910650375067,0),(3,0),(13,0),(5,0),(3,0),(95,0),(29,0),(3,0),(5,0),(17,0),(3,0),(205,0),(2004350607491,0),(3,0),(11,0),(7,0),(3,0),(174110267389,0),(5,0),(3,0),(37,0),(65,0),(3,0),(5,0),(2185,0),(3,0),(17,0),(2977753568921,0),(3,0),(7,0),(2676434422127,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1773 : safe 14973326485 14961260160 1 1773 48 :=
  scan_sound 14973326485 14961260160 1 1773 [(3,0),(5,0),(2143594340033,0),(3,0),(13,0),(774196340375,0),(3,0),(1575893942851,0),(933161356997,0),(3,0),(11,0),(5,0),(3,0),(7,0),(136693462889,0),(3,0),(5,0),(13,0),(3,0),(411278726827,0),(7,0),(3,0),(23,0),(17,0),(3,0),(95,0),(5,0),(3,0),(31,0),(3348161908583,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(2203337781847,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(95,0),(3,0),(5,0),(1425571899251,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1869 : safe 14973326485 14961260160 1 1869 48 :=
  scan_sound 14973326485 14961260160 1 1869 [(3,0),(65,0),(5165978757473,0),(3,0),(2318120330989,0),(5509607276087,0),(3,0),(7,0),(5,0),(3,0),(992474285137,0),(31,0),(3,0),(5,0),(7,0),(3,0),(4555766094805,0),(11,0),(3,0),(4983077376331,0),(23,0),(3,0),(5268556739065,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(115,0),(2699274688181,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(65,0),(2534120191151,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_1965 : safe 14973326485 14961260160 1 1965 48 :=
  scan_sound 14973326485 14961260160 1 1965 [(3,0),(7,0),(11,0),(3,0),(3658561388173,0),(5,0),(3,0),(962852162947,0),(7,0),(3,0),(5,0),(4511789186939,0),(3,0),(11,0),(5881065121193,0),(3,0),(1676233708405,0),(4196736202367,0),(3,0),(4824595027435,0),(5,0),(3,0),(7,0),(2753351177315,0),(3,0),(5,0),(294113196497,0),(3,0),(43,0),(7,0),(3,0),(845,0),(3787648556117,0),(3,0),(19,0),(5,0),(3,0),(4949008947607,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(65,0),(3,0),(11,0),(29,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_2061 : safe 14973326485 14961260160 1 2061 48 :=
  scan_sound 14973326485 14961260160 1 2061 [(3,0),(215,0),(5,0),(3,0),(115,0),(19,0),(3,0),(5,0),(31,0),(3,0),(1133515867537,0),(4591700708891,0),(3,0),(4663649358439,0),(95,0),(3,0),(7,0),(5,0),(3,0),(4150899529867,0),(11,0),(3,0),(5,0),(7,0),(3,0),(1706258549263,0),(3639116776049,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(4981229825377,0),(2665,0),(3,0),(5,0),(5172521579033,0),(3,0),(510432813925,0),(565713141743,0),(3,0),(19,0),(7,0),(3,0),(5203611239689,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_2157 : safe 14973326485 14961260160 1 2157 48 :=
  scan_sound 14973326485 14961260160 1 2157 [(3,0),(17,0),(115,0),(3,0),(5,0),(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(4055436843707,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(95,0),(3,0),(115,0),(47,0),(3,0),(205,0),(5,0),(3,0),(7,0),(1063282987925,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(1864487527429,0),(3137155248527,0),(3,0),(5558083640443,0),(5,0),(3,0),(13,0),(3737454558707,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_2253 : safe 14973326485 14961260160 1 2253 48 :=
  scan_sound 14973326485 14961260160 1 2253 [(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(1870747691875,0),(6484504404197,0),(3,0),(2084213630929,0),(5,0),(3,0),(43,0),(1875372156041,0),(3,0),(5,0),(65,0),(3,0),(29,0),(2669634448973,0),(3,0),(1947001376377,0),(11,0),(3,0),(7,0),(5,0),(3,0),(341142815677,0),(5744960924039,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(2260213704613,0),(5,0),(3,0),(65,0),(5666264611229,0),(3,0),(5,0),(3724230732947,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_2349 : safe 14973326485 14961260160 1 2349 48 :=
  scan_sound 14973326485 14961260160 1 2349 [(3,0),(4794224296735,0),(13,0),(3,0),(5329270854925,0),(7,0),(3,0),(17,0),(5,0),(3,0),(23,0),(1128032482811,0),(3,0),(5,0),(205,0),(3,0),(6779666611957,0),(6174925970687,0),(3,0),(7,0),(383639686637,0),(3,0),(95,0),(5,0),(3,0),(2252191805167,0),(7,0),(3,0),(5,0),(29,0),(3,0),(4721992296019,0),(19,0),(3,0),(65,0),(41,0),(3,0),(2953833304087,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(115,0),(3,0),(4525376218345,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_2445 : safe 14973326485 14961260160 1 2445 19 :=
  scan_sound 14973326485 14961260160 1 2445 [(3,0),(3520152946879,0),(31,0),(3,0),(11,0),(5,0),(3,0),(205,0),(23,0),(3,0),(5,0),(3362139173531,0),(3,0),(7,0),(100403338697,0),(3,0),(4369222063765,0),(37,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 14973326485 14961260160 1 := block (n:=1219) (join (join (join (join z_2_1_2_1_11_45 (join z_2_1_2_1_11_141 z_2_1_2_1_11_237)) (join z_2_1_2_1_11_333 (join z_2_1_2_1_11_429 z_2_1_2_1_11_525))) (join (join z_2_1_2_1_11_621 (join z_2_1_2_1_11_717 z_2_1_2_1_11_813)) (join (join z_2_1_2_1_11_909 z_2_1_2_1_11_1005) (join z_2_1_2_1_11_1101 z_2_1_2_1_11_1197)))) (join (join (join z_2_1_2_1_11_1293 (join z_2_1_2_1_11_1389 z_2_1_2_1_11_1485)) (join z_2_1_2_1_11_1581 (join z_2_1_2_1_11_1677 z_2_1_2_1_11_1773))) (join (join z_2_1_2_1_11_1869 (join z_2_1_2_1_11_1965 z_2_1_2_1_11_2061)) (join (join z_2_1_2_1_11_2157 z_2_1_2_1_11_2253) (join z_2_1_2_1_11_2349 z_2_1_2_1_11_2445))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_45 : safe 14973326485 14961260160 2 45 48 :=
  scan_sound 14973326485 14961260160 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_141 : safe 14973326485 14961260160 2 141 48 :=
  scan_sound 14973326485 14961260160 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_237 : safe 14973326485 14961260160 2 237 48 :=
  scan_sound 14973326485 14961260160 2 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_333 : safe 14973326485 14961260160 2 333 48 :=
  scan_sound 14973326485 14961260160 2 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_429 : safe 14973326485 14961260160 2 429 48 :=
  scan_sound 14973326485 14961260160 2 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_525 : safe 14973326485 14961260160 2 525 48 :=
  scan_sound 14973326485 14961260160 2 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_621 : safe 14973326485 14961260160 2 621 48 :=
  scan_sound 14973326485 14961260160 2 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_717 : safe 14973326485 14961260160 2 717 48 :=
  scan_sound 14973326485 14961260160 2 717 [(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_813 : safe 14973326485 14961260160 2 813 48 :=
  scan_sound 14973326485 14961260160 2 813 [(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_909 : safe 14973326485 14961260160 2 909 48 :=
  scan_sound 14973326485 14961260160 2 909 [(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1005 : safe 14973326485 14961260160 2 1005 48 :=
  scan_sound 14973326485 14961260160 2 1005 [(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1101 : safe 14973326485 14961260160 2 1101 48 :=
  scan_sound 14973326485 14961260160 2 1101 [(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1197 : safe 14973326485 14961260160 2 1197 48 :=
  scan_sound 14973326485 14961260160 2 1197 [(3,0),(11,0),(0,0),(3,0),(5,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(3676218553509233,0),(3,0),(7,0),(5,0),(3,0),(613239925614905,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(65,0),(4470508109226161,0),(3,0),(2795,0),(5,0),(3,0),(188176036157537,0),(3360081767926265,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1293 : safe 14973326485 14961260160 2 1293 48 :=
  scan_sound 14973326485 14961260160 2 1293 [(3,0),(5,0),(635072501213201,0),(3,0),(1205237999444921,0),(1235,0),(3,0),(1630007505471641,0),(7,0),(3,0),(13,0),(5,0),(3,0),(2554330196661569,0),(1839845313854753,0),(3,0),(5,0),(5104362240087569,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(65,0),(29,0),(3,0),(365463520952609,0),(37,0),(3,0),(5251472638088489,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1389 : safe 14973326485 14961260160 2 1389 48 :=
  scan_sound 14973326485 14961260160 2 1389 [(3,0),(13,0),(7,0),(3,0),(11,0),(2705869844833121,0),(3,0),(23,0),(5,0),(3,0),(1443685892475185,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(4232782179560657,0),(3,0),(1407242687264009,0),(4843863872366009,0),(3,0),(65,0),(5,0),(3,0),(65,0),(11,0),(3,0),(5,0),(1971230629646273,0),(3,0),(95,0),(1240810275627017,0),(3,0),(31,0),(65,0),(3,0),(7,0),(5,0),(3,0),(13,0),(2152789752937265,0),(3,0),(5,0),(7,0),(3,0),(2023423753395041,0),(2034348193293305,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1485 : safe 14973326485 14961260160 2 1485 48 :=
  scan_sound 14973326485 14961260160 2 1485 [(3,0),(5028077228470097,0),(95,0),(3,0),(95,0),(5,0),(3,0),(2981132668332953,0),(19,0),(3,0),(5,0),(11,0),(3,0),(2795,0),(17,0),(3,0),(37,0),(7,0),(3,0),(920888001671369,0),(5,0),(3,0),(11,0),(95,0),(3,0),(5,0),(29,0),(3,0),(23,0),(845,0),(3,0),(7,0),(2600414623771337,0),(3,0),(4584472202503313,0),(5,0),(3,0),(1463799880939937,0),(7,0),(3,0),(5,0),(5345892552142577,0),(3,0),(4040177033548457,0),(11,0),(3,0),(19,0),(2168737411591097,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1581 : safe 14973326485 14961260160 2 1581 48 :=
  scan_sound 14973326485 14961260160 2 1581 [(3,0),(6101920958765969,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(215,0),(3,0),(2614644596730161,0),(7,0),(3,0),(95,0),(3924233292342497,0),(3,0),(794660484572105,0),(5,0),(3,0),(981353260004105,0),(65,0),(3,0),(5,0),(215,0),(3,0),(7,0),(23,0),(3,0),(2717047919843993,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(5355564012275969,0),(3,0),(11,0),(4602958007674289,0),(3,0),(845,0),(4748880792416345,0),(3,0),(7,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1677 : safe 14973326485 14961260160 2 1677 48 :=
  scan_sound 14973326485 14961260160 2 1677 [(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(65,0),(3,0),(6539832096332273,0),(65,0),(3,0),(13,0),(5,0),(3,0),(4181370633854345,0),(29,0),(3,0),(5,0),(17,0),(3,0),(95,0),(5112130767124697,0),(3,0),(11,0),(7,0),(3,0),(3817987214104025,0),(5,0),(3,0),(37,0),(7466619119430473,0),(3,0),(5,0),(4778129429240969,0),(3,0),(17,0),(6253403631223361,0),(3,0),(7,0),(95,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1773 : safe 14973326485 14961260160 2 1773 48 :=
  scan_sound 14973326485 14961260160 2 1773 [(3,0),(5,0),(65,0),(3,0),(13,0),(837341210279009,0),(3,0),(6237505240220249,0),(8284449992917865,0),(3,0),(11,0),(5,0),(3,0),(7,0),(4908772511288417,0),(3,0),(5,0),(13,0),(3,0),(3365195910129545,0),(7,0),(3,0),(23,0),(17,0),(3,0),(65,0),(5,0),(3,0),(31,0),(95,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(8075936031852641,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(9552405538030937,0),(3,0),(5,0),(7635967120050425,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1869 : safe 14973326485 14961260160 2 1869 48 :=
  scan_sound 14973326485 14961260160 2 1869 [(3,0),(806955900556241,0),(95,0),(3,0),(8843604755530553,0),(8854211104175777,0),(3,0),(7,0),(5,0),(3,0),(1259664230082161,0),(31,0),(3,0),(5,0),(7,0),(3,0),(65,0),(11,0),(3,0),(1235,0),(23,0),(3,0),(8760921069558401,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(3674815514396153,0),(65,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(95,0),(5697758697259505,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_1965 : safe 14973326485 14961260160 2 1965 48 :=
  scan_sound 14973326485 14961260160 2 1965 [(3,0),(7,0),(11,0),(3,0),(9470811531492473,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(95,0),(3,0),(11,0),(7816655563775585,0),(3,0),(6841205239969865,0),(8023274400028241,0),(3,0),(1688293739353481,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(2181004413931505,0),(3,0),(43,0),(7,0),(3,0),(215,0),(3619347896549897,0),(3,0),(19,0),(5,0),(3,0),(6200440206227297,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(10669647542067929,0),(3,0),(11,0),(29,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_2061 : safe 14973326485 14961260160 2 2061 48 :=
  scan_sound 14973326485 14961260160 2 2061 [(3,0),(1235,0),(5,0),(3,0),(6769696754182457,0),(19,0),(3,0),(5,0),(31,0),(3,0),(7942545259627505,0),(65,0),(3,0),(1300937954252609,0),(65,0),(3,0),(7,0),(5,0),(3,0),(6454975050133961,0),(11,0),(3,0),(5,0),(7,0),(3,0),(1486166388352433,0),(215,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(2947088041958033,0),(9450901646796425,0),(3,0),(5,0),(105190607574593,0),(3,0),(65,0),(215,0),(3,0),(19,0),(7,0),(3,0),(9556683775797281,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_2157 : safe 14973326485 14961260160 2 2157 48 :=
  scan_sound 14973326485 14961260160 2 2157 [(3,0),(17,0),(65,0),(3,0),(5,0),(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(2869153130670185,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(9273346390304537,0),(3,0),(6486743990025329,0),(47,0),(3,0),(65,0),(5,0),(3,0),(7,0),(12041903941684745,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(8316031732320617,0),(65,0),(3,0),(1166790354895337,0),(5,0),(3,0),(13,0),(11025143369026553,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_2253 : safe 14973326485 14961260160 2 2253 48 :=
  scan_sound 14973326485 14961260160 2 2253 [(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(7704573157830809,0),(7693620464266409,0),(3,0),(13090972681132145,0),(5,0),(3,0),(43,0),(12741138970530209,0),(3,0),(5,0),(95,0),(3,0),(29,0),(3548166838705913,0),(3,0),(65,0),(11,0),(3,0),(7,0),(5,0),(3,0),(9446379542618201,0),(4559074102774913,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(1662524980090025,0),(5,0),(3,0),(3734330590649513,0),(5106334652237081,0),(3,0),(5,0),(13487995177257785,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_2349 : safe 14973326485 14961260160 2 2349 48 :=
  scan_sound 14973326485 14961260160 2 2349 [(3,0),(3404049831010193,0),(13,0),(3,0),(15843223810943993,0),(7,0),(3,0),(17,0),(5,0),(3,0),(23,0),(215,0),(3,0),(5,0),(11024879397473,0),(3,0),(16848262522901321,0),(8485997864400977,0),(3,0),(7,0),(1267741961582777,0),(3,0),(1247296041046721,0),(5,0),(3,0),(8611576911665009,0),(7,0),(3,0),(5,0),(29,0),(3,0),(184204131057209,0),(19,0),(3,0),(16919205468763985,0),(41,0),(3,0),(868377709431905,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(14061958884596057,0),(3,0),(15219517088985953,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_2445 : safe 14973326485 14961260160 2 2445 19 :=
  scan_sound 14973326485 14961260160 2 2445 [(3,0),(65,0),(31,0),(3,0),(11,0),(5,0),(3,0),(7760423241018905,0),(23,0),(3,0),(5,0),(13855967357377961,0),(3,0),(7,0),(65,0),(3,0),(95,0),(37,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 14973326485 14961260160 2 := block (n:=1219) (join (join (join (join z_2_1_2_1_12_45 (join z_2_1_2_1_12_141 z_2_1_2_1_12_237)) (join z_2_1_2_1_12_333 (join z_2_1_2_1_12_429 z_2_1_2_1_12_525))) (join (join z_2_1_2_1_12_621 (join z_2_1_2_1_12_717 z_2_1_2_1_12_813)) (join (join z_2_1_2_1_12_909 z_2_1_2_1_12_1005) (join z_2_1_2_1_12_1101 z_2_1_2_1_12_1197)))) (join (join (join z_2_1_2_1_12_1293 (join z_2_1_2_1_12_1389 z_2_1_2_1_12_1485)) (join z_2_1_2_1_12_1581 (join z_2_1_2_1_12_1677 z_2_1_2_1_12_1773))) (join (join z_2_1_2_1_12_1869 (join z_2_1_2_1_12_1965 z_2_1_2_1_12_2061)) (join (join z_2_1_2_1_12_2157 z_2_1_2_1_12_2253) (join z_2_1_2_1_12_2349 z_2_1_2_1_12_2445))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_45 : safe 14973326485 14961260160 3 45 48 :=
  scan_sound 14973326485 14961260160 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_141 : safe 14973326485 14961260160 3 141 48 :=
  scan_sound 14973326485 14961260160 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_237 : safe 14973326485 14961260160 3 237 48 :=
  scan_sound 14973326485 14961260160 3 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_333 : safe 14973326485 14961260160 3 333 27 :=
  scan_sound 14973326485 14961260160 3 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 14973326485 14961260160 3 := block (n:=171) (join (join z_2_1_2_1_13_45 z_2_1_2_1_13_141) (join z_2_1_2_1_13_237 z_2_1_2_1_13_333)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_45 : safe 14973326485 14961260160 4 45 37 :=
  scan_sound 14973326485 14961260160 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 14973326485 14961260160 4 := block (n:=37) z_2_1_2_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_15_45 : safe 14973326485 14961260160 5 45 5 :=
  scan_sound 14973326485 14961260160 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_2_1_15 : barrier 14973326485 14961260160 5 := block (n:=5) z_2_1_2_1_15_45 (by decide)
private lemma b_2_1_2_1_16 : barrier 14973326485 14961260160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 14973326485 14961260160 [] := by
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

private lemma row_2_1_2_1 : certified 348216895 340028640 [43] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 58871817971 (by decide)) (takeCase (fun _ => quick 4940316738617 (by decide)) (takeCase (fun _ => quick 237537560956907 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_2_2 : certified 14276892695 13949270160 [43] := branch (takeCase (fun _ => quick 39210970441 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_3 : certified 585352600495 571928172480 [43] := branch (takeCase (fun _ => quick 4720332099617 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 23999456620295 23449063167600 [43] := branch (takeCase (fun _ => quick 125965733491513 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 983977721432095 961411597967520 [43] := branch (takeCase (fun _ => quick 2314479659617553 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [41, 43] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8008988585 7821273600 [43] := branch (takeCase (fun _ => quick 10936877431 (by decide)) (takeCase (fun _ => quick 1569310964197 (by decide)) (takeCase (fun _ => quick 88539117420079 (by decide)) (takeCase (fun _ => quick 1463757591997453 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 328368531985 320858438400 [43] := branch (takeCase (fun _ => quick 1048782513311 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 13463109811385 13155382195200 [43] := branch (takeCase (fun _ => quick 92743542889351 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 551987502266785 539370856224000 [43] := branch (takeCase (fun _ => quick 3470187485512751 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [41, 43] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 184206737455 179889907680 [43] := branch (takeCase (fun _ => quick 1502963155745 (by decide)) (takeCase (fun _ => quick 58141066206659 (by decide)) (takeCase (fun _ => quick 679122904636073 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 7552476235655 7379769307920 [43] := branch (takeCase (fun _ => quick 2298130763065 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 309651525661855 302574824717760 [43] := branch (takeCase (fun _ => quick 1622453419295249 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [41, 43] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4236754961465 4137468491520 [43] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 173706953420065 169734719306880 [43] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [41, 43] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 97445364113695 95161775919840 [43] := branch (takeCase (fun _ => quick 612858095439377 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [41, 43] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_7_1 : certified 2241243374614985 2188720846771200 [43] := branch (takeCase (fun _ => quick 5338034527538071 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [41, 43] := branch (takeCase row_2_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [41, 43] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 41, 43] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

private lemma row_2_2_1_1 : certified 287657435 281123136 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_2 : certified 11793954835 11532741984 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 483552148235 472849114752 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 19825638077635 19386820398240 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 812851161183035 794859643021248 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [41, 43] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6616121005 6477545592 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 271260961205 265733596548 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 11121699409405 10895231685744 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 455989675785605 446704653342780 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [41, 43] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 152170783115 148995262080 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6239002107715 6112353251520 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 255799086416315 250610030818560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [41, 43] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3499928011645 3426902741304 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 143497048477445 140584605315876 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [41, 43] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 80498344267835 78818774763456 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_5_2 : certified 3300432114981235 3233446402796064 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [41, 43] := branch (takeCase row_2_2_5_1 (takeCase row_2_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_6_1 : certified 1851461918160205 1812831831272952 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [41, 43] := branch (takeCase row_2_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [41, 43] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 41, 43] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5465491265 5342077440 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 224085141865 219152367360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 9187490816465 8985374254080 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 376687123475065 368400471609600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [41, 43] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 125706299095 123090367680 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5153958262895 5049635797920 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 211312288778695 207037998437760 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [41, 43] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2891244879185 2831301043200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 118541040046585 116150754700800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [41, 43] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 66498632221255 65120146580160 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_4_2 : certified 2726443921071455 2671476489467040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [41, 43] := branch (takeCase row_2_3_4_1 (takeCase row_2_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_5_1 : certified 1529468541088865 1497763593930240 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [41, 43] := branch (takeCase row_2_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [41, 43] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 41, 43] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 103844334035 101500209216 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4257617695435 4163925249504 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 174562325512835 170723351901312 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [41, 43] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2388419682805 2338733987352 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 97925206995005 95943777623988 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [41, 43] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 54933652704515 53795110884480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_2 : certified 2252279760885115 2206880382237120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [41, 43] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4_1 : certified 1263474012203845 1237291779518424 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [41, 43] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [41, 43] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 41, 43] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1973042346665 1928504712960 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_1_2 : certified 80894736213265 79114610010240 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_3 : certified 3316684184743865 3243744927198720 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [41, 43] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase row_2_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_5_2_1 : certified 45379973973295 44435962761120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_2 : certified 1860578932905095 1822932472319280 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [41, 43] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 1043739401385785 1022107497868800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [41, 43] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [41, 43] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 41, 43] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 37487804586635 36641590284096 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2 : certified 1536999988052035 1503177620464224 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [41, 43] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 862219505492605 844283309462712 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [41, 43] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [41, 43] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 41, 43] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 712268287146065 696190216135680 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [41, 43] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [41, 43] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 41, 43] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [41, 43] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 41, 43] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [41, 43] := branch (capEnd (by decide))

private lemma row_2_9_2 : certified 144243014345701895 137879505382911600 [41, 43] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 41, 43] := branch (takeCase row_2_9_1 (takeCase row_2_9_2 (capEnd (by decide))))

private lemma row_2_10_1 : certified 119157272720362435 113694492684660768 [41, 43] := branch (capEnd (by decide))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 41, 43] := branch (takeCase row_2_10_1 (capEnd (by decide)))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 41, 43] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_45 : safe 8463184535 8444620800 1 45 48 :=
  scan_sound 8463184535 8444620800 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_141 : safe 8463184535 8444620800 1 141 48 :=
  scan_sound 8463184535 8444620800 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_237 : safe 8463184535 8444620800 1 237 48 :=
  scan_sound 8463184535 8444620800 1 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_333 : safe 8463184535 8444620800 1 333 48 :=
  scan_sound 8463184535 8444620800 1 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_429 : safe 8463184535 8444620800 1 429 48 :=
  scan_sound 8463184535 8444620800 1 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(94390185259,0),(3,0),(373910610383,0),(619498496461,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(551698908317,0),(13,0),(3,0),(5,0),(501103123909,0),(3,0),(205,0),(17,0),(3,0),(7,0),(743562249457,0),(3,0),(822733400981,0),(5,0),(3,0),(395449499327,0),(7,0),(3,0),(5,0),(11,0),(3,0),(844782053483,0),(206406249001,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_525 : safe 8463184535 8444620800 1 525 48 :=
  scan_sound 8463184535 8444620800 1 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(833587735903,0),(3,0),(5,0),(894100720609,0),(3,0),(19,0),(7,0),(3,0),(790236715439,0),(13,0),(3,0),(174342287921,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(387061332739,0),(3,0),(7,0),(11,0),(3,0),(581740016489,0),(19,0),(3,0),(318499498451,0),(5,0),(3,0),(426287575157,0),(215,0),(3,0),(5,0),(95,0),(3,0),(13,0),(542689369351,0),(3,0),(322830067019,0),(419444466697,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_621 : safe 8463184535 8444620800 1 621 48 :=
  scan_sound 8463184535 8444620800 1 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(649908470293,0),(3,0),(5,0),(7,0),(3,0),(866712418883,0),(115,0),(3,0),(84421945829,0),(11,0),(3,0),(72597113231,0),(5,0),(3,0),(826185576977,0),(204987626743,0),(3,0),(5,0),(23,0),(3,0),(11,0),(749326978531,0),(3,0),(654386277959,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(1094444133553,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(850509585127,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_717 : safe 8463184535 8444620800 1 717 48 :=
  scan_sound 8463184535 8444620800 1 717 [(3,0),(1010227297997,0),(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(882440305951,0),(3,0),(11,0),(948422802337,0),(3,0),(970394233541,0),(5,0),(3,0),(7,0),(648197635693,0),(3,0),(5,0),(66849058519,0),(3,0),(531393478043,0),(7,0),(3,0),(13,0),(426071652547,0),(3,0),(215,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(1053280717969,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1261032834827,0),(921366867913,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_813 : safe 8463184535 8444620800 1 813 48 :=
  scan_sound 8463184535 8444620800 1 813 [(3,0),(5,0),(19,0),(3,0),(705054259223,0),(723107247061,0),(3,0),(115,0),(1000965056767,0),(3,0),(7,0),(5,0),(3,0),(405319062437,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(1157633179831,0),(3,0),(65,0),(215,0),(3,0),(1263817654301,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(1231436983279,0),(3,0),(703793878643,0),(65,0),(3,0),(369721503509,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(668413067689,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_909 : safe 8463184535 8444620800 1 909 2 :=
  scan_sound 8463184535 8444620800 1 909 [(3,0),(95,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 8463184535 8444620800 1 := block (n:=434) (join (join (join z_3_1_1_1_11_45 z_3_1_1_1_11_141) (join z_3_1_1_1_11_237 (join z_3_1_1_1_11_333 z_3_1_1_1_11_429))) (join (join z_3_1_1_1_11_525 z_3_1_1_1_11_621) (join z_3_1_1_1_11_717 (join z_3_1_1_1_11_813 z_3_1_1_1_11_909)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_45 : safe 8463184535 8444620800 2 45 48 :=
  scan_sound 8463184535 8444620800 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_141 : safe 8463184535 8444620800 2 141 48 :=
  scan_sound 8463184535 8444620800 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_237 : safe 8463184535 8444620800 2 237 48 :=
  scan_sound 8463184535 8444620800 2 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_333 : safe 8463184535 8444620800 2 333 48 :=
  scan_sound 8463184535 8444620800 2 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_429 : safe 8463184535 8444620800 2 429 48 :=
  scan_sound 8463184535 8444620800 2 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(44938982330707,0),(3,0),(50985031480843,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(215,0),(13,0),(3,0),(5,0),(91691695072627,0),(3,0),(128219292871003,0),(17,0),(3,0),(7,0),(225815696761483,0),(3,0),(65,0),(5,0),(3,0),(215,0),(7,0),(3,0),(5,0),(11,0),(3,0),(341289382663123,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_525 : safe 8463184535 8444620800 2 525 48 :=
  scan_sound 8463184535 8444620800 2 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(181296229553323,0),(3,0),(5,0),(269662052511787,0),(3,0),(19,0),(7,0),(3,0),(47080916517067,0),(13,0),(3,0),(271049514384907,0),(5,0),(3,0),(15336203523763,0),(261650738563003,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(220820985823387,0),(19,0),(3,0),(474068427607267,0),(5,0),(3,0),(403576473406483,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(52456348722427,0),(3,0),(191245587700627,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_621 : safe 8463184535 8444620800 2 621 48 :=
  scan_sound 8463184535 8444620800 2 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(261752838293203,0),(3,0),(5,0),(7,0),(3,0),(199162906690243,0),(44886818812267,0),(3,0),(447291745636147,0),(11,0),(3,0),(16055,0),(5,0),(3,0),(65,0),(404899336991323,0),(3,0),(5,0),(23,0),(3,0),(11,0),(631209171695107,0),(3,0),(483803655288187,0),(7,0),(3,0),(547347946102747,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(220466648664043,0),(19,0),(3,0),(7,0),(435831042437563,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_717 : safe 8463184535 8444620800 2 717 48 :=
  scan_sound 8463184535 8444620800 2 717 [(3,0),(695323964947363,0),(7,0),(3,0),(5,0),(7493765760787,0),(3,0),(17,0),(95,0),(3,0),(11,0),(683703503452843,0),(3,0),(766182755949427,0),(5,0),(3,0),(7,0),(3391350252643,0),(3,0),(5,0),(65,0),(3,0),(503037276063283,0),(7,0),(3,0),(13,0),(395590633938883,0),(3,0),(460246465561147,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(972228530954827,0),(3,0),(7,0),(13,0),(3,0),(391201806440107,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(302029369429723,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_813 : safe 8463184535 8444620800 2 813 48 :=
  scan_sound 8463184535 8444620800 2 813 [(3,0),(5,0),(19,0),(3,0),(34040730246043,0),(215,0),(3,0),(973099722712507,0),(861534317580523,0),(3,0),(7,0),(5,0),(3,0),(54976089784243,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(215,0),(3,0),(516380952158707,0),(791599132514683,0),(3,0),(103637637773827,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(751275242927947,0),(3,0),(95,0),(1203872534923147,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(86038321169947,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_909 : safe 8463184535 8444620800 2 909 2 :=
  scan_sound 8463184535 8444620800 2 909 [(3,0),(124100438632483,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 8463184535 8444620800 2 := block (n:=434) (join (join (join z_3_1_1_1_12_45 z_3_1_1_1_12_141) (join z_3_1_1_1_12_237 (join z_3_1_1_1_12_333 z_3_1_1_1_12_429))) (join (join z_3_1_1_1_12_525 z_3_1_1_1_12_621) (join z_3_1_1_1_12_717 (join z_3_1_1_1_12_813 z_3_1_1_1_12_909)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_45 : safe 8463184535 8444620800 3 45 48 :=
  scan_sound 8463184535 8444620800 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_141 : safe 8463184535 8444620800 3 141 48 :=
  scan_sound 8463184535 8444620800 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_237 : safe 8463184535 8444620800 3 237 48 :=
  scan_sound 8463184535 8444620800 3 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_333 : safe 8463184535 8444620800 3 333 48 :=
  scan_sound 8463184535 8444620800 3 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_429 : safe 8463184535 8444620800 3 429 9 :=
  scan_sound 8463184535 8444620800 3 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 8463184535 8444620800 3 := block (n:=201) (join (join z_3_1_1_1_13_45 z_3_1_1_1_13_141) (join z_3_1_1_1_13_237 (join z_3_1_1_1_13_333 z_3_1_1_1_13_429))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_45 : safe 8463184535 8444620800 4 45 44 :=
  scan_sound 8463184535 8444620800 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 8463184535 8444620800 4 := block (n:=44) z_3_1_1_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_15_45 : safe 8463184535 8444620800 5 45 7 :=
  scan_sound 8463184535 8444620800 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_15 : barrier 8463184535 8444620800 5 := block (n:=7) z_3_1_1_1_15_45 (by decide)
private lemma b_3_1_1_1_16 : barrier 8463184535 8444620800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 8463184535 8444620800 [] := by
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

private lemma row_3_1_1_1 : certified 196818245 191923200 [43] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 65062896841 (by decide)) (takeCase (fun _ => quick 554804466907 (by decide)) (takeCase (fun _ => quick 44090484434449 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 8069548045 7873420800 [43] := branch (takeCase (fun _ => quick 41682327563 (by decide)) (takeCase (fun _ => quick 568368341921 (by decide)) (takeCase (fun _ => quick 57000451689827 (by decide)) (takeCase (fun _ => quick 4524793338776489 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 330851469845 322814822400 [43] := branch (takeCase (fun _ => quick 839141823763 (by decide)) (takeCase (fun _ => quick 47841152570041 (by decide)) (takeCase (fun _ => quick 267871739531947 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 13564910263645 13235412288000 [43] := branch (takeCase (fun _ => quick 71093595851483 (by decide)) (takeCase (fun _ => quick 939151449828881 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 556161320809445 542651908377600 [43] := branch (takeCase (fun _ => quick 2438471202790243 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [41, 43] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4526819635 4422230400 [43] := branch (takeCase (fun _ => quick 4806498101 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 185599605035 181416737600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 7609583806435 7438191532800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 311992936063835 304965958136000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [41, 43] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 104116851605 101719296000 [43] := branch (takeCase (fun _ => quick 440999826067 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4268790915805 4172913024000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 175020427548005 171091855872000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [41, 43] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2394687586915 2339551804800 [43] := branch (takeCase (fun _ => quick 10016378014949 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 98182191063515 95977327611200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [41, 43] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 55077814499045 53809699507200 [43] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_2 : certified 2258190394460845 2207478863116800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [41, 43] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6_1 : certified 1266789733478035 1237623096662400 [43] := branch (takeCase (fun _ => quick 2848763214573461 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [41, 43] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [41, 43] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 41, 43] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3739546655 3656136960 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 153321412855 149988666240 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 6286177927055 6149622366720 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 257733295009255 252134604086400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [41, 43] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 86009573065 84243489120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3526392495665 3455988851280 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 144582092322265 141697548699840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [41, 43] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1978220180495 1937752588800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_3_2 : certified 81107027400295 79493993107200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_3 : certified 3325388123412095 3259299854361600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [41, 43] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase row_3_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_4_1 : certified 45499064151385 44568461881440 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_2 : certified 1865461630206785 1828368090993360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [41, 43] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 1046478475481855 1025074775612160 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [41, 43] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [41, 43] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 41, 43] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 71051386445 69476198400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 2913106844245 2850178329600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 119437380614045 116858965708800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [41, 43] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1634181888235 1600847404800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_2_2 : certified 67001457417635 65672859011200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_3 : certified 2747059754123035 2692625334873600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [41, 43] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase row_3_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 37586183429405 36822385152000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_2 : certified 1541033520605605 1510594514688000 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [41, 43] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 864482218876315 846917753337600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [41, 43] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [41, 43] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 41, 43] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1349976342455 1320057365760 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_2 : certified 55349030040655 54153781933440 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_3 : certified 2269310231666855 2220336489208320 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [41, 43] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 31049455876465 30416321802720 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 1273027690935065 1247793392049680 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [41, 43] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 714137485158695 699630403852800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [41, 43] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [41, 43] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 41, 43] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 25649550506645 25081099545600 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 1051631570772445 1028922250406400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [41, 43] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 589939661652835 577910335363200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [41, 43] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [41, 43] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 41, 43] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 487341459626255 476540900962560 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [41, 43] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [41, 43] := branch (capEnd (by decide))

private lemma row_3_6_4 : certified 144621549738357185 138310796157249520 [41, 43] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 41, 43] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (takeCase row_3_6_4 (capEnd (by decide))))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [41, 43] := branch (capEnd (by decide))

private lemma row_3_7_3 : certified 119469975870816805 114256354232832000 [41, 43] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 41, 43] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (takeCase row_3_7_3 (capEnd (by decide)))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [41, 43] := branch (capEnd (by decide))

private lemma row_3_8_2 : certified 98692588762848665 94378263678563760 [41, 43] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 41, 43] := branch (takeCase row_3_8_1 (takeCase row_3_8_2 (capEnd (by decide))))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [41, 43] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 41, 43] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 41, 43] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_45 : safe 110021398955 109783618560 1 45 48 :=
  scan_sound 110021398955 109783618560 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_141 : safe 110021398955 109783618560 1 141 48 :=
  scan_sound 110021398955 109783618560 1 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_237 : safe 110021398955 109783618560 1 237 48 :=
  scan_sound 110021398955 109783618560 1 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_333 : safe 110021398955 109783618560 1 333 48 :=
  scan_sound 110021398955 109783618560 1 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_429 : safe 110021398955 109783618560 1 429 48 :=
  scan_sound 110021398955 109783618560 1 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(5214217500865,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(2247922229969,0),(13,0),(3,0),(5,0),(1386107866777,0),(3,0),(205,0),(17,0),(3,0),(7,0),(339685219189,0),(3,0),(2491623870377,0),(5,0),(3,0),(6652579465979,0),(7,0),(3,0),(5,0),(11,0),(3,0),(7324942736471,0),(259780542349,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_525 : safe 110021398955 109783618560 1 525 48 :=
  scan_sound 110021398955 109783618560 1 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(1972609272859,0),(3,0),(5,0),(4935320130085,0),(3,0),(19,0),(7,0),(3,0),(11367112711595,0),(13,0),(3,0),(9523518864821,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(1319529235279,0),(3,0),(7,0),(11,0),(3,0),(8079770004941,0),(19,0),(3,0),(140029251935,0),(5,0),(3,0),(6477778350089,0),(215,0),(3,0),(5,0),(95,0),(3,0),(13,0),(10906576771171,0),(3,0),(9419607569591,0),(10182381463789,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_621 : safe 110021398955 109783618560 1 621 48 :=
  scan_sound 110021398955 109783618560 1 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(6590492057641,0),(3,0),(5,0),(7,0),(3,0),(1800446691215,0),(115,0),(3,0),(9157340562233,0),(11,0),(3,0),(6841481895179,0),(5,0),(3,0),(396482594069,0),(4750752863251,0),(3,0),(5,0),(23,0),(3,0),(11,0),(3679524860335,0),(3,0),(9693191816867,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(9631593751093,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(9074718993859,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_717 : safe 110021398955 109783618560 1 717 48 :=
  scan_sound 110021398955 109783618560 1 717 [(3,0),(3776918784449,0),(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(14015934218971,0),(3,0),(11,0),(1506958110949,0),(3,0),(8757862256537,0),(5,0),(3,0),(7,0),(7892488011745,0),(3,0),(5,0),(13142879004019,0),(3,0),(2539301276231,0),(7,0),(3,0),(13,0),(7657724729359,0),(3,0),(215,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(6350315936149,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(7719318140279,0),(13192982098861,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_813 : safe 110021398955 109783618560 1 813 48 :=
  scan_sound 110021398955 109783618560 1 813 [(3,0),(5,0),(19,0),(3,0),(5523195507635,0),(13244676294889,0),(3,0),(115,0),(4580449717819,0),(3,0),(7,0),(5,0),(3,0),(3450263970809,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(16254458678995,0),(3,0),(65,0),(215,0),(3,0),(12053143841873,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(15335704074475,0),(3,0),(8101853206655,0),(65,0),(3,0),(4376885092649,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(11608155837709,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_909 : safe 110021398955 109783618560 1 909 8 :=
  scan_sound 110021398955 109783618560 1 909 [(3,0),(95,0),(11,0),(3,0),(7,0),(115,0),(3,0),(13,0)] (by decide)
private lemma b_4_1_1_1_11 : barrier 110021398955 109783618560 1 := block (n:=440) (join (join (join z_4_1_1_1_11_45 z_4_1_1_1_11_141) (join z_4_1_1_1_11_237 (join z_4_1_1_1_11_333 z_4_1_1_1_11_429))) (join (join z_4_1_1_1_11_525 z_4_1_1_1_11_621) (join z_4_1_1_1_11_717 (join z_4_1_1_1_11_813 z_4_1_1_1_11_909)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_45 : safe 110021398955 109783618560 2 45 48 :=
  scan_sound 110021398955 109783618560 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_141 : safe 110021398955 109783618560 2 141 48 :=
  scan_sound 110021398955 109783618560 2 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_237 : safe 110021398955 109783618560 2 237 48 :=
  scan_sound 110021398955 109783618560 2 237 [(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_333 : safe 110021398955 109783618560 2 333 48 :=
  scan_sound 110021398955 109783618560 2 333 [(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_429 : safe 110021398955 109783618560 2 429 48 :=
  scan_sound 110021398955 109783618560 2 429 [(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(215,0),(13,0),(3,0),(5,0),(105206932427647,0),(3,0),(4968349996817671,0),(17,0),(3,0),(7,0),(253887201044215,0),(3,0),(65,0),(5,0),(3,0),(215,0),(7,0),(3,0),(5,0),(11,0),(3,0),(145211344693087,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_525 : safe 110021398955 109783618560 2 525 48 :=
  scan_sound 110021398955 109783618560 2 525 [(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(3580572379566487,0),(3,0),(5,0),(511907155918615,0),(3,0),(19,0),(7,0),(3,0),(3597013104646711,0),(13,0),(3,0),(355640687744119,0),(5,0),(3,0),(3935973919065535,0),(5278692492642535,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(2423429540556103,0),(19,0),(3,0),(4537894927306927,0),(5,0),(3,0),(498282113299615,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(1629565664294695,0),(3,0),(7333336971075103,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_621 : safe 110021398955 109783618560 2 621 48 :=
  scan_sound 110021398955 109783618560 2 621 [(3,0),(7,0),(5,0),(3,0),(17,0),(758994567700063,0),(3,0),(5,0),(7,0),(3,0),(5352525876264463,0),(6768754856365399,0),(3,0),(4060606203563071,0),(11,0),(3,0),(16055,0),(5,0),(3,0),(65,0),(2152495233667591,0),(3,0),(5,0),(23,0),(3,0),(11,0),(7210386234186319,0),(3,0),(301379496740263,0),(7,0),(3,0),(2895784681117063,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(10696507735933399,0),(19,0),(3,0),(7,0),(5239794084796135,0),(3,0),(23,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_717 : safe 110021398955 109783618560 2 717 48 :=
  scan_sound 110021398955 109783618560 2 717 [(3,0),(116220756344431,0),(7,0),(3,0),(5,0),(6236466397024159,0),(3,0),(17,0),(95,0),(3,0),(11,0),(6808474489876375,0),(3,0),(11499892433952127,0),(5,0),(3,0),(7,0),(2157064482656815,0),(3,0),(5,0),(65,0),(3,0),(9553068362869567,0),(7,0),(3,0),(13,0),(3614726623870735,0),(3,0),(9613879866927463,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(6687545463106999,0),(3,0),(7,0),(13,0),(3,0),(7653071675720599,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(4693122714348679,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_813 : safe 110021398955 109783618560 2 813 48 :=
  scan_sound 110021398955 109783618560 2 813 [(3,0),(5,0),(19,0),(3,0),(319579539949639,0),(215,0),(3,0),(14751747005346535,0),(9050422109089495,0),(3,0),(7,0),(5,0),(3,0),(14899600716568255,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(215,0),(3,0),(2651357621969407,0),(8396055565776295,0),(3,0),(13386573072536143,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(12815263801555639,0),(3,0),(95,0),(7085925484598263,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(11404923108553927,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_909 : safe 110021398955 109783618560 2 909 8 :=
  scan_sound 110021398955 109783618560 2 909 [(3,0),(1687098867998959,0),(11,0),(3,0),(7,0),(1235,0),(3,0),(13,0)] (by decide)
private lemma b_4_1_1_1_12 : barrier 110021398955 109783618560 2 := block (n:=440) (join (join (join z_4_1_1_1_12_45 z_4_1_1_1_12_141) (join z_4_1_1_1_12_237 (join z_4_1_1_1_12_333 z_4_1_1_1_12_429))) (join (join z_4_1_1_1_12_525 z_4_1_1_1_12_621) (join z_4_1_1_1_12_717 (join z_4_1_1_1_12_813 z_4_1_1_1_12_909)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_13_45 : safe 110021398955 109783618560 3 45 48 :=
  scan_sound 110021398955 109783618560 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_13_141 : safe 110021398955 109783618560 3 141 47 :=
  scan_sound 110021398955 109783618560 3 141 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_4_1_1_1_13 : barrier 110021398955 109783618560 3 := block (n:=95) (join z_4_1_1_1_13_45 z_4_1_1_1_13_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_14_45 : safe 110021398955 109783618560 4 45 17 :=
  scan_sound 110021398955 109783618560 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma b_4_1_1_1_14 : barrier 110021398955 109783618560 4 := block (n:=17) z_4_1_1_1_14_45 (by decide)
private lemma b_4_1_1_1_15 : barrier 110021398955 109783618560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_4_1_1_1_16 : barrier 110021398955 109783618560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_4_1_1_1_1 : certified 110021398955 109783618560 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_4_1_1_1_11
  · exact b_4_1_1_1_12
  · exact b_4_1_1_1_13
  · exact b_4_1_1_1_14
  · exact b_4_1_1_1_15
  · exact b_4_1_1_1_16

private lemma row_4_1_1_1 : certified 2558637185 2495082240 [43] := branch (takeCase row_4_1_1_1_1 (takeCase (fun _ => quick 171197722285 (by decide)) (takeCase (fun _ => quick 7851931784839 (by decide)) (takeCase (fun _ => quick 650487817250581 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 104904124585 102357778560 [43] := branch (takeCase (fun _ => quick 454184068727 (by decide)) (takeCase (fun _ => quick 16366383268709 (by decide)) (takeCase (fun _ => quick 1249525902066479 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4301069107985 4196728327680 [43] := branch (takeCase (fun _ => quick 30973398780319 (by decide)) (takeCase (fun _ => quick 1410333038034013 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 176343833427385 172065920841600 [43] := branch (takeCase (fun _ => quick 81005896841351 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [41, 43] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 58848655255 57490853280 [43] := branch (takeCase (fun _ => quick 453125511497 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2412794865455 2358493814320 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 98924589483655 96699615216960 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [41, 43] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1353519070865 1322393587200 [43] := branch (takeCase (fun _ => quick 191337454879 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_3_2 : certified 55494281905465 54249622636800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_3 : certified 2275265558124065 2224266013670400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [41, 43] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 31130938629895 30415156467360 [43] := branch (takeCase (fun _ => quick 237076656005177 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2 : certified 1276368483825695 1247745585553840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [41, 43] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 716011588487585 699548702711040 [43] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [41, 43] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [41, 43] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 41, 43] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 48614106515 47531316672 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1993178367115 1949915681568 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_3 : certified 81720313051715 79947674642304 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_4 : certified 3350532835120315 3277855792032480 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [41, 43] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 1118124449845 1095200754984 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_2 : certified 45843102443645 44929307162796 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_3 : certified 1879567200189445 1842127669883088 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [41, 43] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 25716862346435 25191597836160 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 1054391356203835 1033455311231040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [41, 43] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 591487833968005 579408730703208 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [41, 43] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [41, 43] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 41, 43] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 923668023785 903219770880 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2 : certified 37870388975185 37053515838720 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3 : certified 1552685947982585 1519215654620160 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [41, 43] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 21244364547055 20811688887360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 871018946429255 853774760783840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [41, 43] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 488620384582265 478706478566400 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [41, 43] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [41, 43] := branch (capEnd (by decide))

private lemma row_4_3_6 : certified 145001078517376055 138677203247768480 [41, 43] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 41, 43] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (takeCase row_4_3_6 (capEnd (by decide))))))))

private lemma row_4_4_1_1 : certified 17549692451915 17161300400832 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 719537390528515 704021918824608 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [41, 43] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 403642926394045 395424963402504 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [41, 43] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [41, 43] := branch (capEnd (by decide))

private lemma row_4_4_5 : certified 119783499644788915 114560260825754016 [41, 43] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 41, 43] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (takeCase row_4_4_5 (capEnd (by decide)))))))

private lemma row_4_5_1_1 : certified 333444156586385 326064832369920 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [41, 43] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [41, 43] := branch (capEnd (by decide))

private lemma row_4_5_4 : certified 98951586663086495 94636759348190640 [41, 43] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 41, 43] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (takeCase row_4_5_4 (capEnd (by decide))))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [41, 43] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 41, 43] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [41, 43] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 41, 43] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [41, 43] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 41, 43] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 41, 43] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 33262283405 32436149760 [43] := branch (takeCase (fun _ => quick 188544247435 (by decide)) (takeCase (fun _ => quick 1781282293537 (by decide)) (takeCase (fun _ => quick 366395818309603 (by decide)) (takeCase (fun _ => quick 12574813732950313 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_1_2 : certified 1363753619605 1330654429440 [43] := branch (takeCase (fun _ => quick 3484059460499 (by decide)) (takeCase (fun _ => quick 70209607615289 (by decide)) (takeCase (fun _ => quick 16074917089296683 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_3 : certified 55913898403805 54557603896320 [43] := branch (takeCase (fun _ => quick 132728667177307 (by decide)) (takeCase (fun _ => quick 19969900957757329 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_4 : certified 2292469834556005 2236862532038400 [43] := branch (takeCase (fun _ => quick 6390156352600547 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [41, 43] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 765032518315 747382950720 [43] := branch (takeCase (fun _ => quick 1688766204845 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_2 : certified 31366333250915 30660495811680 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 1286019663287515 1257098123111040 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [41, 43] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 17595747921245 17191159372800 [43] := branch (takeCase (fun _ => quick 23323186676443 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 721425664771045 705246847603200 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [41, 43] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 404702202188635 395398017080640 [43] := branch (takeCase (fun _ => quick 3308990528269277 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [41, 43] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [41, 43] := branch (capEnd (by decide))

private lemma row_5_1_7 : certified 120097846195832245 114543057647692800 [41, 43] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 41, 43] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (takeCase row_5_1_7 (capEnd (by decide)))))))))

private lemma row_5_2_1_1 : certified 631983384695 617908652928 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 25911318772495 25348966880832 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 1062364069672295 1039322354224896 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [41, 43] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 14535617847985 14237645211216 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 595960331767385 584082445212504 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [41, 43] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 334319210503655 327491586051840 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [41, 43] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [41, 43] := branch (capEnd (by decide))

private lemma row_5_2_6 : certified 99211264248730985 94871532503284488 [41, 43] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 41, 43] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (takeCase row_5_2_6 (capEnd (by decide))))))))

private lemma row_5_3_1_1 : certified 12007684309205 11741886213120 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 492315056677405 481696903457280 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [41, 43] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 276176739111715 270552628160640 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [41, 43] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [41, 43] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 41, 43] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 228146001874895 223097459856768 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [41, 43] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [41, 43] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 41, 43] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [41, 43] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 41, 43] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [41, 43] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 41, 43] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [41, 43] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 41, 43] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 41, 43] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 432409684265 421670027520 [43] := branch (takeCase (fun _ => quick 2438168581879 (by decide)) (takeCase (fun _ => quick 25290220544101 (by decide)) (takeCase (fun _ => quick 279788618048431 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 17728797054865 17298510890880 [43] := branch (takeCase (fun _ => quick 126559300395551 (by decide)) (takeCase (fun _ => quick 2193176092900061 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 726880679249465 709248986288640 [43] := branch (takeCase (fun _ => quick 731352969811207 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [41, 43] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 9945422738095 9715980217440 [43] := branch (takeCase (fun _ => quick 2284024689185 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 407762332261895 398586521777360 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [41, 43] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 228744722976185 223485114585600 [43] := branch (takeCase (fun _ => quick 1779700822783111 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [41, 43] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [41, 43] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 41, 43] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 8215784001035 8032814024256 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 336847144042435 329536632471264 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [41, 43] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 188963032023805 185089423142232 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [41, 43] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [41, 43] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 41, 43] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 156099896019665 152644549962240 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [41, 43] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2_1 : certified 3590297608452295 3517184838713280 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [41, 43] := branch (takeCase row_6_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [41, 43] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 41, 43] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1_1 : certified 2965898024373635 2900267532783936 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [41, 43] := branch (takeCase row_6_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [41, 43] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 41, 43] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [41, 43] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 41, 43] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [41, 43] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 41, 43] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 41, 43] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5621325895445 5481710438400 [43] := branch (takeCase (fun _ => quick 4883103128083 (by decide)) (takeCase (fun _ => quick 2058967512218041 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 230474361713245 224880644889600 [43] := branch (takeCase (fun _ => quick 1203910352363483 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [41, 43] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 129290495595235 126307744684800 [43] := branch (takeCase (fun _ => quick 592626317065061 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [41, 43] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3_1 : certified 2973681398690405 2905306532352000 [43] := branch (takeCase (fun _ => quick 21319025667134947 (by decide)) (capEnd (by decide)))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [41, 43] := branch (takeCase row_7_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [41, 43] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 41, 43] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 106805192013455 104426583851520 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [41, 43] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2_1 : certified 2456519416309465 2406162536245440 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [41, 43] := branch (takeCase row_7_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [41, 43] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 41, 43] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1_1 : certified 2029298648255645 1984379178700800 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [41, 43] := branch (takeCase row_7_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [41, 43] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 41, 43] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [41, 43] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 41, 43] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [41, 43] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 41, 43] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 41, 43] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 73077236640785 71262235779840 [43] := branch (takeCase (fun _ => quick 244786780240543 (by decide)) (takeCase (fun _ => quick 6799801129843549 (by decide)) (capEnd (by decide))))

private lemma row_8_1_1_2 : certified 2996166702272185 2923448386872960 [43] := branch (takeCase (fun _ => quick 14977528842070919 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [41, 43] := branch (takeCase row_8_1_1_1 (takeCase row_8_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_8_1_2_1 : certified 1680776442738055 1642000682760480 [43] := branch (takeCase (fun _ => quick 10957761662503097 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [41, 43] := branch (takeCase row_8_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [41, 43] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 41, 43] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1388467496174915 1357545591605952 [43] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [41, 43] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [41, 43] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 41, 43] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [41, 43] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 41, 43] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [41, 43] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 41, 43] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 41, 43] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 950004076330205 926409065218560 [43] := branch (takeCase (fun _ => quick 3763093705207387 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [41, 43] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [41, 43] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 41, 43] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [41, 43] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 41, 43] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [41, 43] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 41, 43] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4_1 : certified 158928730720704295 151711615976821824 [41, 43] := branch (capEnd (by decide))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 41, 43] := branch (takeCase row_9_4_1 (capEnd (by decide)))

private lemma row_9_5 : certified 131288951464929635 120105075267814560 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 41, 43] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (takeCase row_9_5 (capEnd (by decide)))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [41, 43] := branch (capEnd (by decide))

private lemma row_10_1_3 : certified 159345805681044385 151975201414252800 [41, 43] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 41, 43] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (takeCase row_10_1_3 (capEnd (by decide)))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [41, 43] := branch (capEnd (by decide))

private lemma row_10_2_2 : certified 131633491649558405 125865216633542316 [41, 43] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 41, 43] := branch (takeCase row_10_2_1 (takeCase row_10_2_2 (capEnd (by decide))))

private lemma row_10_3_1 : certified 108740710493113465 103801930022565120 [41, 43] := branch (capEnd (by decide))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 41, 43] := branch (takeCase row_10_3_1 (capEnd (by decide)))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 41, 43] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_11_1_2 : certified 90065020602329435 85892273818209600 [41, 43] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 41, 43] := branch (takeCase row_11_1_1 (takeCase row_11_1_2 (capEnd (by decide))))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [41, 43] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 41, 43] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 41, 43] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [41, 43] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 41, 43] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 41, 43] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 41, 43] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 41, 43] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 41, 43] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 41, 43] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def start : Finset ℕ := {1,3,5,13,15,19,23,39,41}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 159 at hi
  have u : i ≤ 128 := by omega
  interval_cases i
  · exact ⟨{3,5,23},by decide,by decide⟩
  · exact ⟨{13,19},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{15,19},by decide,by decide⟩
  · exact ⟨{1,15,19},by decide,by decide⟩
  · exact ⟨{13,23},by decide,by decide⟩
  · exact ⟨{1,13,23},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{1,39},by decide,by decide⟩
  · exact ⟨{41},by decide,by decide⟩
  · exact ⟨{1,41},by decide,by decide⟩
  · exact ⟨{1,3,39},by decide,by decide⟩
  · exact ⟨{3,41},by decide,by decide⟩
  · exact ⟨{1,3,41},by decide,by decide⟩
  · exact ⟨{5,41},by decide,by decide⟩
  · exact ⟨{1,5,41},by decide,by decide⟩
  · exact ⟨{1,3,5,39},by decide,by decide⟩
  · exact ⟨{3,5,41},by decide,by decide⟩
  · exact ⟨{1,3,5,41},by decide,by decide⟩
  · exact ⟨{13,15,23},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{1,13,39},by decide,by decide⟩
  · exact ⟨{13,41},by decide,by decide⟩
  · exact ⟨{1,13,41},by decide,by decide⟩
  · exact ⟨{15,41},by decide,by decide⟩
  · exact ⟨{1,15,41},by decide,by decide⟩
  · exact ⟨{19,39},by decide,by decide⟩
  · exact ⟨{1,19,39},by decide,by decide⟩
  · exact ⟨{19,41},by decide,by decide⟩
  · exact ⟨{1,19,41},by decide,by decide⟩
  · exact ⟨{23,39},by decide,by decide⟩
  · exact ⟨{1,23,39},by decide,by decide⟩
  · exact ⟨{23,41},by decide,by decide⟩
  · exact ⟨{1,23,41},by decide,by decide⟩
  · exact ⟨{1,3,23,39},by decide,by decide⟩
  · exact ⟨{3,23,41},by decide,by decide⟩
  · exact ⟨{1,3,23,41},by decide,by decide⟩
  · exact ⟨{5,23,41},by decide,by decide⟩
  · exact ⟨{1,5,23,41},by decide,by decide⟩
  · exact ⟨{13,19,39},by decide,by decide⟩
  · exact ⟨{1,13,19,39},by decide,by decide⟩
  · exact ⟨{13,19,41},by decide,by decide⟩
  · exact ⟨{1,13,19,41},by decide,by decide⟩
  · exact ⟨{13,23,39},by decide,by decide⟩
  · exact ⟨{1,13,23,39},by decide,by decide⟩
  · exact ⟨{13,23,41},by decide,by decide⟩
  · exact ⟨{1,13,23,41},by decide,by decide⟩
  · exact ⟨{15,23,41},by decide,by decide⟩
  · exact ⟨{39,41},by decide,by decide⟩
  · exact ⟨{1,39,41},by decide,by decide⟩
  · exact ⟨{1,19,23,39},by decide,by decide⟩
  · exact ⟨{3,39,41},by decide,by decide⟩
  · exact ⟨{1,3,39,41},by decide,by decide⟩
  · exact ⟨{5,39,41},by decide,by decide⟩
  · exact ⟨{1,5,39,41},by decide,by decide⟩
  · exact ⟨{1,3,19,23,41},by decide,by decide⟩
  · exact ⟨{3,5,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,39,41},by decide,by decide⟩
  · exact ⟨{13,15,23,39},by decide,by decide⟩
  · exact ⟨{1,13,15,23,39},by decide,by decide⟩
  · exact ⟨{13,15,23,41},by decide,by decide⟩
  · exact ⟨{13,39,41},by decide,by decide⟩
  · exact ⟨{1,13,39,41},by decide,by decide⟩
  · exact ⟨{15,39,41},by decide,by decide⟩
  · exact ⟨{1,15,39,41},by decide,by decide⟩
  · exact ⟨{1,3,13,39,41},by decide,by decide⟩
  · exact ⟨{3,15,39,41},by decide,by decide⟩
  · exact ⟨{19,39,41},by decide,by decide⟩
  · exact ⟨{1,19,39,41},by decide,by decide⟩
  · exact ⟨{1,5,15,39,41},by decide,by decide⟩
  · exact ⟨{3,19,39,41},by decide,by decide⟩
  · exact ⟨{23,39,41},by decide,by decide⟩
  · exact ⟨{1,23,39,41},by decide,by decide⟩
  · exact ⟨{1,5,19,39,41},by decide,by decide⟩
  · exact ⟨{3,23,39,41},by decide,by decide⟩
  · exact ⟨{1,3,23,39,41},by decide,by decide⟩
  · exact ⟨{5,23,39,41},by decide,by decide⟩
  · exact ⟨{1,5,23,39,41},by decide,by decide⟩
  · exact ⟨{1,13,15,19,23,39},by decide,by decide⟩
  · exact ⟨{3,5,23,39,41},by decide,by decide⟩
  · exact ⟨{13,19,39,41},by decide,by decide⟩
  · exact ⟨{1,13,19,39,41},by decide,by decide⟩
  · exact ⟨{15,19,39,41},by decide,by decide⟩
  · exact ⟨{1,15,19,39,41},by decide,by decide⟩
  · exact ⟨{13,23,39,41},by decide,by decide⟩
  · exact ⟨{1,13,23,39,41},by decide,by decide⟩
  · exact ⟨{15,23,39,41},by decide,by decide⟩
  · exact ⟨{1,15,23,39,41},by decide,by decide⟩
  · exact ⟨{1,3,13,23,39,41},by decide,by decide⟩
  · exact ⟨{3,15,23,39,41},by decide,by decide⟩
  · exact ⟨{19,23,39,41},by decide,by decide⟩
  · exact ⟨{1,19,23,39,41},by decide,by decide⟩
  · exact ⟨{1,5,15,23,39,41},by decide,by decide⟩
  · exact ⟨{3,19,23,39,41},by decide,by decide⟩
  · exact ⟨{1,3,19,23,39,41},by decide,by decide⟩
  · exact ⟨{5,19,23,39,41},by decide,by decide⟩
  · exact ⟨{1,5,19,23,39,41},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 41, 43, 57, 65, 69, 95, 115, 123, 129, 195, 205, 215, 247, 285, 299, 345, 437, 533, 559, 615, 645, 741, 779, 817, 897, 943, 989, 1235, 1311, 1495, 1599, 1677, 1763, 2185, 2337, 2451, 2665, 2795, 2829, 2967, 3705, 3895, 4085, 4485, 4715, 4945, 5289, 5681, 6555, 7995, 8385, 8815, 10127, 10621, 11685, 12255, 12259, 12857, 14145, 14835, 17043, 17917, 18791, 22919, 26445, 28405, 30381, 31863, 33497, 36777, 38571, 40549, 50635, 53105, 53751, 56373, 61295, 64285, 68757, 85215, 89585, 93955, 100491, 114595, 121647, 151905, 159315, 167485, 183885, 192855, 202745, 232921, 244283, 268755, 281865, 343785, 435461, 502455, 527137, 608235, 698763, 732849, 770431, 1164605, 1221415, 1306383, 1581411, 2177305, 2311293, 2635685, 3493815, 3664245, 3852155, 6531915, 7907055, 10015603, 11556465, 30046809, 50078015]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 150234045 39 31 147811395 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 45 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*41^g*43^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*41^g*43^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 41 g*geomSum 43 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 150234045 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 41)) (Nat.le_self_pow hh.ne' 43))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 45^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 45^8 ≤ m := by
      rw [show 45^8=45^7*45 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 150234045*45^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 45 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 45) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=43) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*41^g*43^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*41^g) (43^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (41^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 41),
      sigSum (by norm_num : Nat.Prime 43)]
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
  have lim : 3*N*45^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 150234045 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*41^(g-1)*43^(h-1)*m
  have en : 3*N*m = 150234045*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (30046809*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 150234045*M = 30046809*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (30046809*M) := (show Odd 30046809 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 43 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (41, 1, false), (43, 1, false)] 45 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*41^e5*43^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := caseK
