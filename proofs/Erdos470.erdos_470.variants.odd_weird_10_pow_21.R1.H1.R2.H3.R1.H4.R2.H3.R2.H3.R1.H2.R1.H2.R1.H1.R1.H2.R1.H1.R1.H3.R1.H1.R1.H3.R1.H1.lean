import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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

private def limit (N D : ℕ) := max 55 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*55*(3000000*55) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*55+1) ≤ N*u*(3000000*55) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*55+1) ≤ N*u^2*(3000000*55))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 55 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*55^3*(3000000*55)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*55 ≤ q := by omega
  have pp : 55 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*55 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 55^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<55) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 55^3 ≤ p^a*q^(b-1) := by
      have l : 55^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 55^3=55*55^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 55 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*55+1) ≤ N*p^a*(3000000*55) := by
    have t : D*(u+1)*(3000000*55+1) ≤ N*u*(3000000*55) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*55+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*55 ≤ q-3000000*55 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    55 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 55 n)
    (cap : 10^21 ≤ 3*(N*(55+2*n)^a)*(55+2*n) ∨
      D*(55+2*n)^2 ≤ N*(54+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 55+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (54+2*n) (by omega)
      rw [show 54+2*n+1 = 55+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (54+2*n)^2*x) eq
      have pos : 0 < (54+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-27) (by omega)
  rw [show 55+2*(k-27)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*55^2≤N*54^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*55^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*55^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*55^2) :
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
private lemma z_1_1_1_1_11_55 : safe 46669415 46448640 1 55 48 :=
  scan_sound 46669415 46448640 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_151 : safe 46669415 46448640 1 151 48 :=
  scan_sound 46669415 46448640 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(7832749,15),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(557695613,13),(1498615267,13),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_247 : safe 46669415 46448640 1 247 48 :=
  scan_sound 46669415 46448640 1 247 [(13,0),(3,0),(2220505001,13),(11,0),(3,0),(2263441331,12),(7,0),(3,0),(1402008053,11),(5,0),(3,0),(1008333503,10),(354176029,10),(3,0),(5,0),(68282023,10),(3,0),(1013870507,10),(1296361033,10),(3,0),(7,0),(17,0),(3,0),(2147227895,9),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1101211777,8),(3,0),(65,0),(1361702731,8),(3,0),(265,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(2668706617,7),(3,0),(5,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_343 : safe 46669415 46448640 1 343 40 :=
  scan_sound 46669415 46448640 1 343 [(7,0),(3,0),(1955715977,6),(3176289103,7),(3,0),(1960528019,6),(5,0),(3,0),(54548693,5),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(435148423,5),(3,0),(13,0),(95,0),(3,0),(2605490381,5),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(2679420223,5),(3,0),(82750979,4),(13,0),(3,0),(11,0),(1382284843,4),(3,0),(7,0),(5,0),(3,0),(1717558193,4),(1862624119,4)] (by decide)
private lemma b_1_1_1_1_11 : barrier 46669415 46448640 1 := block (n:=184) (join (join z_1_1_1_1_11_55 z_1_1_1_1_11_151) (join z_1_1_1_1_11_247 z_1_1_1_1_11_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_55 : safe 46669415 46448640 2 55 48 :=
  scan_sound 46669415 46448640 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_151 : safe 46669415 46448640 2 151 48 :=
  scan_sound 46669415 46448640 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(359567372275,0),(3,0),(148532402203,0),(406166180971,0),(3,0),(169729355395,0),(5,0),(3,0),(95,0),(114345655315,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_247 : safe 46669415 46448640 2 247 48 :=
  scan_sound 46669415 46448640 2 247 [(13,0),(3,0),(473535410347,0),(11,0),(3,0),(390546369715,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(559324071955,0),(3,0),(5,0),(95,0),(3,0),(198946306915,0),(392288129131,0),(3,0),(7,0),(17,0),(3,0),(660318182635,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(784396113787,0),(3,0),(95,0),(606163495075,0),(3,0),(328888859227,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(255235368715,0),(3,0),(5,0),(440444079571,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_343 : safe 46669415 46448640 2 343 40 :=
  scan_sound 46669415 46448640 2 343 [(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(457223537251,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(1002358611883,0),(3,0),(534648646579,0),(5,0),(3,0),(977230562731,0),(17,0),(3,0),(5,0),(155,0),(3,0),(1333642013779,0),(13,0),(3,0),(11,0),(805822210147,0),(3,0),(7,0),(5,0),(3,0),(65,0),(147501010411,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 46669415 46448640 2 := block (n:=184) (join (join z_1_1_1_1_12_55 z_1_1_1_1_12_151) (join z_1_1_1_1_12_247 z_1_1_1_1_12_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_55 : safe 46669415 46448640 3 55 48 :=
  scan_sound 46669415 46448640 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_151 : safe 46669415 46448640 3 151 48 :=
  scan_sound 46669415 46448640 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(71731408211821,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(105259850845507,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_247 : safe 46669415 46448640 3 247 48 :=
  scan_sound 46669415 46448640 3 247 [(13,0),(3,0),(75316831248401,0),(11,0),(3,0),(86831361849779,0),(7,0),(3,0),(166101824084741,0),(5,0),(3,0),(81126257863463,0),(116087824875709,0),(3,0),(5,0),(70089274529119,0),(3,0),(65,0),(160441373176561,0),(3,0),(7,0),(17,0),(3,0),(46574996517071,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(50835714254011,0),(3,0),(3445,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(336591935002945,0),(3,0),(5,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_343 : safe 46669415 46448640 3 343 40 :=
  scan_sound 46669415 46448640 3 343 [(7,0),(3,0),(92859327506609,0),(231150098223703,0),(3,0),(113322845534291,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(230234657203711,0),(3,0),(13,0),(95,0),(3,0),(385289920366541,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(542391294797479,0),(3,0),(265,0),(13,0),(3,0),(11,0),(414982134703963,0),(3,0),(7,0),(5,0),(3,0),(443588294808233,0),(65,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 46669415 46448640 3 := block (n:=184) (join (join z_1_1_1_1_13_55 z_1_1_1_1_13_151) (join z_1_1_1_1_13_247 z_1_1_1_1_13_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_55 : safe 46669415 46448640 4 55 48 :=
  scan_sound 46669415 46448640 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_151 : safe 46669415 46448640 4 151 48 :=
  scan_sound 46669415 46448640 4 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(17782836164115763,0),(3,0),(22085438139800131,0),(15258753843114211,0),(3,0),(155,0),(5,0),(3,0),(20221418842812403,0),(4956150989582707,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_247 : safe 46669415 46448640 4 247 48 :=
  scan_sound 46669415 46448640 4 247 [(13,0),(3,0),(16535155460509027,0),(11,0),(3,0),(7814381397673651,0),(7,0),(3,0),(9039866040589459,0),(5,0),(3,0),(10181811132123139,0),(30723159971465587,0),(3,0),(5,0),(37165501593719203,0),(3,0),(155,0),(155,0),(3,0),(7,0),(17,0),(3,0),(31106685710854627,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(2744803728256771,0),(3,0),(36602627504872147,0),(59994052806506899,0),(3,0),(60842298797140675,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(34722345358165027,0),(3,0),(5,0),(102975616723858675,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_343 : safe 46669415 46448640 4 343 15 :=
  scan_sound 46669415 46448640 4 343 [(7,0),(3,0),(25257992369909731,0),(155,0),(3,0),(19402443037897267,0),(5,0),(3,0),(117697594097546515,0),(19,0),(3,0),(5,0),(53850345727473139,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 46669415 46448640 4 := block (n:=159) (join (join z_1_1_1_1_14_55 z_1_1_1_1_14_151) (join z_1_1_1_1_14_247 z_1_1_1_1_14_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_55 : safe 46669415 46448640 5 55 42 :=
  scan_sound 46669415 46448640 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 46669415 46448640 5 := block (n:=42) z_1_1_1_1_15_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_55 : safe 46669415 46448640 6 55 7 :=
  scan_sound 46669415 46448640 6 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 46669415 46448640 6 := block (n:=7) z_1_1_1_1_16_55 (by decide)
private lemma row_1_1_1_1_1 : certified 46669415 46448640 [] := by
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
private lemma z_1_1_1_1_21_55 : safe 2473478995 2462638080 1 55 48 :=
  scan_sound 2473478995 2462638080 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_151 : safe 2473478995 2462638080 1 151 48 :=
  scan_sound 2473478995 2462638080 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(115,0),(3,0),(65,0),(5,0),(3,0),(85121569321,0),(32468830391,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_247 : safe 2473478995 2462638080 1 247 48 :=
  scan_sound 2473478995 2462638080 1 247 [(13,0),(3,0),(685633573,0),(11,0),(3,0),(36660555079,0),(7,0),(3,0),(72230036161,0),(5,0),(3,0),(15206854051,0),(110953949513,0),(3,0),(5,0),(118031326955,0),(3,0),(105326259295,0),(22481205317,0),(3,0),(7,0),(17,0),(3,0),(112419697147,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(58913056925,0),(3,0),(65,0),(136418206079,0),(3,0),(265,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(133838665589,0),(3,0),(5,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_343 : safe 2473478995 2462638080 1 343 48 :=
  scan_sound 2473478995 2462638080 1 343 [(7,0),(3,0),(100358406277,0),(47891480051,0),(3,0),(27619790503,0),(5,0),(3,0),(40534624801,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(167215647563,0),(3,0),(13,0),(95,0),(3,0),(65895063865,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(125406475811,0),(3,0),(197268253783,0),(13,0),(3,0),(11,0),(2045,0),(3,0),(7,0),(5,0),(3,0),(115344807181,0),(26144219771,0),(3,0),(5,0),(7,0),(3,0),(204244014313,0),(155,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_439 : safe 2473478995 2462638080 1 439 9 :=
  scan_sound 2473478995 2462638080 1 439 [(140224979441,0),(3,0),(139207882981,0),(5,0),(3,0),(4371769351,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 2473478995 2462638080 1 := block (n:=201) (join (join z_1_1_1_1_21_55 z_1_1_1_1_21_151) (join z_1_1_1_1_21_247 (join z_1_1_1_1_21_343 z_1_1_1_1_21_439))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_55 : safe 2473478995 2462638080 2 55 48 :=
  scan_sound 2473478995 2462638080 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_151 : safe 2473478995 2462638080 2 151 48 :=
  scan_sound 2473478995 2462638080 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(12747908486687,0),(3,0),(9655268448983,0),(5,0),(3,0),(95,0),(13999917483047,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_247 : safe 2473478995 2462638080 2 247 48 :=
  scan_sound 2473478995 2462638080 2 247 [(13,0),(3,0),(26813863504223,0),(11,0),(3,0),(447288731207,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(26521967427623,0),(3,0),(5,0),(95,0),(3,0),(22513305604151,0),(16353985544735,0),(3,0),(7,0),(17,0),(3,0),(972920646815,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(5435030392559,0),(3,0),(95,0),(28282908930167,0),(3,0),(31808870482511,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(8532448334399,0),(3,0),(5,0),(39136014886631,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_343 : safe 2473478995 2462638080 2 343 48 :=
  scan_sound 2473478995 2462638080 2 343 [(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(56314558487351,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(22756938341471,0),(3,0),(28014766057799,0),(5,0),(3,0),(17840216050271,0),(17,0),(3,0),(5,0),(155,0),(3,0),(62012628515687,0),(13,0),(3,0),(11,0),(2045,0),(3,0),(7,0),(5,0),(3,0),(65,0),(23072049142175,0),(3,0),(5,0),(7,0),(3,0),(25092340134119,0),(14222432596391,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_439 : safe 2473478995 2462638080 2 439 9 :=
  scan_sound 2473478995 2462638080 2 439 [(155,0),(3,0),(44405440042463,0),(5,0),(3,0),(42069258251207,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 2473478995 2462638080 2 := block (n:=201) (join (join z_1_1_1_1_22_55 z_1_1_1_1_22_151) (join z_1_1_1_1_22_247 (join z_1_1_1_1_22_343 z_1_1_1_1_22_439))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_55 : safe 2473478995 2462638080 3 55 48 :=
  scan_sound 2473478995 2462638080 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_151 : safe 2473478995 2462638080 3 151 48 :=
  scan_sound 2473478995 2462638080 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(4031149945140887,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_247 : safe 2473478995 2462638080 3 247 48 :=
  scan_sound 2473478995 2462638080 3 247 [(13,0),(3,0),(7805113937417197,0),(11,0),(3,0),(422015852617543,0),(7,0),(3,0),(7954454757779857,0),(5,0),(3,0),(4777613795811691,0),(9243396863041385,0),(3,0),(5,0),(1321479884757443,0),(3,0),(65,0),(7940438115874637,0),(3,0),(7,0),(17,0),(3,0),(1911881338459507,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(2699954727325487,0),(3,0),(3445,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(2113978763898461,0),(3,0),(5,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_343 : safe 2473478995 2462638080 3 343 48 :=
  scan_sound 2473478995 2462638080 3 343 [(7,0),(3,0),(11207319614983693,0),(16627281127961051,0),(3,0),(5253064981165927,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(14758809074891747,0),(3,0),(13,0),(95,0),(3,0),(2316506327895097,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(6704540425543403,0),(3,0),(265,0),(13,0),(3,0),(11,0),(2045,0),(3,0),(7,0),(5,0),(3,0),(22611768824381221,0),(65,0),(3,0),(5,0),(7,0),(3,0),(8620103303244361,0),(155,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_439 : safe 2473478995 2462638080 3 439 9 :=
  scan_sound 2473478995 2462638080 3 439 [(17068122316252961,0),(3,0),(15733163247450157,0),(5,0),(3,0),(4464283257577351,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 2473478995 2462638080 3 := block (n:=201) (join (join z_1_1_1_1_23_55 z_1_1_1_1_23_151) (join z_1_1_1_1_23_247 (join z_1_1_1_1_23_343 z_1_1_1_1_23_439))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_55 : safe 2473478995 2462638080 4 55 48 :=
  scan_sound 2473478995 2462638080 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_151 : safe 2473478995 2462638080 4 151 9 :=
  scan_sound 2473478995 2462638080 4 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 2473478995 2462638080 4 := block (n:=57) (join z_1_1_1_1_24_55 z_1_1_1_1_24_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_55 : safe 2473478995 2462638080 5 55 9 :=
  scan_sound 2473478995 2462638080 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 2473478995 2462638080 5 := block (n:=9) z_1_1_1_1_25_55 (by decide)
private lemma b_1_1_1_1_26 : barrier 2473478995 2462638080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 2473478995 2462638080 [] := by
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

private lemma row_1_1_1_1 : certified 880555 860160 [53] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 21552261643 (by decide)) (takeCase (fun _ => quick 32230132031 (by decide)) (takeCase (fun _ => quick 52920101960227 (by decide)) (takeCase (fun _ => quick 404376631700471 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_55 : safe 1446751865 1441359360 1 55 48 :=
  scan_sound 1446751865 1441359360 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_151 : safe 1446751865 1441359360 1 151 48 :=
  scan_sound 1446751865 1441359360 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_247 : safe 1446751865 1441359360 1 247 48 :=
  scan_sound 1446751865 1441359360 1 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(52232463713,0),(22230506563,0),(3,0),(5,0),(61873926265,0),(3,0),(50266572533,0),(59193074839,0),(3,0),(7,0),(17,0),(3,0),(83207817257,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(82818124639,0),(3,0),(65,0),(52967019349,0),(3,0),(265,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_343 : safe 1446751865 1441359360 1 343 48 :=
  scan_sound 1446751865 1441359360 1 343 [(7,0),(3,0),(25792075607,0),(50394351313,0),(3,0),(40944863501,0),(5,0),(3,0),(1775048843,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(87597985945,0),(3,0),(13,0),(95,0),(3,0),(26194776467,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(101736415969,0),(3,0),(64757336477,0),(13,0),(3,0),(11,0),(104870742133,0),(3,0),(7,0),(5,0),(3,0),(38218768943,0),(73320040873,0),(3,0),(5,0),(7,0),(3,0),(67164377123,0),(155,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_439 : safe 1446751865 1441359360 1 439 48 :=
  scan_sound 1446751865 1441359360 1 439 [(86606694523,0),(3,0),(14088595319,0),(5,0),(3,0),(91849300013,0),(11,0),(3,0),(5,0),(13176333829,0),(3,0),(62182031777,0),(46413988483,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(18518344883,0),(13,0),(3,0),(5,0),(79135992331,0),(3,0),(77535481991,0),(17,0),(3,0),(7,0),(28948828063,0),(3,0),(14842597691,0),(5,0),(3,0),(11701097393,0),(7,0),(3,0),(5,0),(11,0),(3,0),(115089950405,0),(1798287847,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_535 : safe 1446751865 1441359360 1 535 1 :=
  scan_sound 1446751865 1441359360 1 535 [(5,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 1446751865 1441359360 1 := block (n:=241) (join (join z_1_1_1_2_11_55 (join z_1_1_1_2_11_151 z_1_1_1_2_11_247)) (join z_1_1_1_2_11_343 (join z_1_1_1_2_11_439 z_1_1_1_2_11_535))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_55 : safe 1446751865 1441359360 2 55 48 :=
  scan_sound 1446751865 1441359360 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_151 : safe 1446751865 1441359360 2 151 48 :=
  scan_sound 1446751865 1441359360 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_247 : safe 1446751865 1441359360 2 247 48 :=
  scan_sound 1446751865 1441359360 2 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(65,0),(680036661133,0),(3,0),(5,0),(95,0),(3,0),(17503240611901,0),(371675482165,0),(3,0),(7,0),(17,0),(3,0),(14653200303541,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(9125512118053,0),(3,0),(95,0),(11264822727421,0),(3,0),(28052776434757,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(29671630061005,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_343 : safe 1446751865 1441359360 2 343 48 :=
  scan_sound 1446751865 1441359360 2 343 [(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(4909186596157,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(39575032485109,0),(3,0),(5822509150189,0),(5,0),(3,0),(5785438278901,0),(17,0),(3,0),(5,0),(155,0),(3,0),(40076338968397,0),(13,0),(3,0),(11,0),(22458682742077,0),(3,0),(7,0),(5,0),(3,0),(65,0),(30268387937461,0),(3,0),(5,0),(7,0),(3,0),(19413673894861,0),(38998247545357,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_439 : safe 1446751865 1441359360 2 439 48 :=
  scan_sound 1446751865 1441359360 2 439 [(4805,0),(3,0),(47568414367093,0),(5,0),(3,0),(56036175090541,0),(11,0),(3,0),(5,0),(24328618665565,0),(3,0),(33024945112357,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(17973405316525,0),(13,0),(3,0),(5,0),(43376242249789,0),(3,0),(36351395382997,0),(17,0),(3,0),(7,0),(30649044299941,0),(3,0),(65,0),(5,0),(3,0),(964274277061,0),(7,0),(3,0),(5,0),(11,0),(3,0),(4805,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_535 : safe 1446751865 1441359360 2 535 1 :=
  scan_sound 1446751865 1441359360 2 535 [(5,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 1446751865 1441359360 2 := block (n:=241) (join (join z_1_1_1_2_12_55 (join z_1_1_1_2_12_151 z_1_1_1_2_12_247)) (join z_1_1_1_2_12_343 (join z_1_1_1_2_12_439 z_1_1_1_2_12_535))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_55 : safe 1446751865 1441359360 3 55 48 :=
  scan_sound 1446751865 1441359360 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_151 : safe 1446751865 1441359360 3 151 48 :=
  scan_sound 1446751865 1441359360 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_247 : safe 1446751865 1441359360 3 247 48 :=
  scan_sound 1446751865 1441359360 3 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(4892878830965753,0),(5094300395828131,0),(3,0),(5,0),(3259493434569409,0),(3,0),(65,0),(3577254258248431,0),(3,0),(7,0),(17,0),(3,0),(4938410288841041,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(689864524914661,0),(3,0),(3445,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_343 : safe 1446751865 1441359360 3 343 48 :=
  scan_sound 1446751865 1441359360 3 343 [(7,0),(3,0),(4035336186592559,0),(11884691685863113,0),(3,0),(3795846244733261,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(8707426747821601,0),(3,0),(13,0),(95,0),(3,0),(13581857297959571,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(313562607495289,0),(3,0),(265,0),(13,0),(3,0),(11,0),(4430988322419013,0),(3,0),(7,0),(5,0),(3,0),(8865980707529783,0),(65,0),(3,0),(5,0),(7,0),(3,0),(21367680418998083,0),(155,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_439 : safe 1446751865 1441359360 3 439 48 :=
  scan_sound 1446751865 1441359360 3 439 [(11538106600191883,0),(3,0),(286110579560591,0),(5,0),(3,0),(25965177205501613,0),(11,0),(3,0),(5,0),(15454563895941109,0),(3,0),(5628686041858745,0),(65,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(25458024729348083,0),(13,0),(3,0),(5,0),(6070077529126459,0),(3,0),(23323178741676095,0),(17,0),(3,0),(7,0),(65,0),(3,0),(15905740408159691,0),(5,0),(3,0),(16587804292855913,0),(7,0),(3,0),(5,0),(11,0),(3,0),(29225548636147253,0),(32747080469586271,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_535 : safe 1446751865 1441359360 3 535 1 :=
  scan_sound 1446751865 1441359360 3 535 [(5,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 1446751865 1441359360 3 := block (n:=241) (join (join z_1_1_1_2_13_55 (join z_1_1_1_2_13_151 z_1_1_1_2_13_247)) (join z_1_1_1_2_13_343 (join z_1_1_1_2_13_439 z_1_1_1_2_13_535))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_55 : safe 1446751865 1441359360 4 55 48 :=
  scan_sound 1446751865 1441359360 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_151 : safe 1446751865 1441359360 4 151 19 :=
  scan_sound 1446751865 1441359360 4 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 1446751865 1441359360 4 := block (n:=67) (join z_1_1_1_2_14_55 z_1_1_1_2_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_55 : safe 1446751865 1441359360 5 55 12 :=
  scan_sound 1446751865 1441359360 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 1446751865 1441359360 5 := block (n:=12) z_1_1_1_2_15_55 (by decide)
private lemma b_1_1_1_2_16 : barrier 1446751865 1441359360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 1446751865 1441359360 [] := by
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

private lemma row_1_1_1_2 : certified 27297205 26691840 [53] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 8479774937 (by decide)) (takeCase (fun _ => quick 541145575573 (by decide)) (takeCase (fun _ => quick 22572488645345 (by decide)) (takeCase (fun _ => quick 1563000336892285 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [53] := branch (takeCase (fun _ => quick 265314967597 (by decide)) (takeCase (fun _ => quick 9963583819289 (by decide)) (takeCase (fun _ => quick 755192115846613 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [53] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [53] := branch (takeCase (fun _ => quick 5802802473325 (by decide)) (takeCase (fun _ => quick 1635467575232345 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_7 : certified 781495803822955 764190369546240 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 53] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase row_1_1_1_7 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_55 : safe 1073396545 1070254080 1 55 48 :=
  scan_sound 1073396545 1070254080 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_151 : safe 1073396545 1070254080 1 151 48 :=
  scan_sound 1073396545 1070254080 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_247 : safe 1073396545 1070254080 1 247 48 :=
  scan_sound 1073396545 1070254080 1 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_343 : safe 1073396545 1070254080 1 343 48 :=
  scan_sound 1073396545 1070254080 1 343 [(7,0),(3,0),(799532383,0),(70909165961,0),(3,0),(27716324581,0),(5,0),(3,0),(9029563891,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(15722767121,0),(3,0),(13,0),(95,0),(3,0),(34887561403,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(80399066393,0),(3,0),(29141940469,0),(13,0),(3,0),(11,0),(17675746061,0),(3,0),(7,0),(5,0),(3,0),(20763506551,0),(15989306273,0),(3,0),(5,0),(7,0),(3,0),(7592660683,0),(155,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_439 : safe 1073396545 1070254080 1 439 48 :=
  scan_sound 1073396545 1070254080 1 439 [(47502766691,0),(3,0),(79476212863,0),(5,0),(3,0),(70419443461,0),(11,0),(3,0),(5,0),(61009695773,0),(3,0),(79384589785,0),(20656195115,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(54278697691,0),(13,0),(3,0),(5,0),(74888833907,0),(3,0),(9468862735,0),(17,0),(3,0),(7,0),(89251095911,0),(3,0),(77099201827,0),(5,0),(3,0),(17584182121,0),(7,0),(3,0),(5,0),(11,0),(3,0),(103402620637,0),(56024887151,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_535 : safe 1073396545 1070254080 1 535 48 :=
  scan_sound 1073396545 1070254080 1 535 [(5,0),(3,0),(7,0),(86460754889,0),(3,0),(5,0),(68155082999,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(18035066407,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(119140658309,0),(3,0),(7,0),(11,0),(3,0),(103098881071,0),(19,0),(3,0),(54852644149,0),(5,0),(3,0),(110728998211,0),(55995882317,0),(3,0),(5,0),(95,0),(3,0),(13,0),(5577239009,0),(3,0),(119500764925,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_631 : safe 1073396545 1070254080 1 631 26 :=
  scan_sound 1073396545 1070254080 1 631 [(90385799843,0),(3,0),(5,0),(7,0),(3,0),(60073855813,0),(115,0),(3,0),(111033858643,0),(11,0),(3,0),(49741781017,0),(5,0),(3,0),(24427170631,0),(21377922161,0),(3,0),(5,0),(23,0),(3,0),(11,0),(9425274533,0),(3,0),(92834227873,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1073396545 1070254080 1 := block (n:=314) (join (join z_1_1_2_1_11_55 (join z_1_1_2_1_11_151 z_1_1_2_1_11_247)) (join (join z_1_1_2_1_11_343 z_1_1_2_1_11_439) (join z_1_1_2_1_11_535 z_1_1_2_1_11_631))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_55 : safe 1073396545 1070254080 2 55 48 :=
  scan_sound 1073396545 1070254080 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_151 : safe 1073396545 1070254080 2 151 48 :=
  scan_sound 1073396545 1070254080 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_247 : safe 1073396545 1070254080 2 247 48 :=
  scan_sound 1073396545 1070254080 2 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_343 : safe 1073396545 1070254080 2 343 48 :=
  scan_sound 1073396545 1070254080 2 343 [(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(26905361886101,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(19591210999181,0),(3,0),(7003093833413,0),(5,0),(3,0),(4176082495373,0),(17,0),(3,0),(5,0),(155,0),(3,0),(2331411672869,0),(13,0),(3,0),(11,0),(19691020012949,0),(3,0),(7,0),(5,0),(3,0),(65,0),(31080747776333,0),(3,0),(5,0),(7,0),(3,0),(33276911222693,0),(23017874028005,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_439 : safe 1073396545 1070254080 2 439 48 :=
  scan_sound 1073396545 1070254080 2 439 [(155,0),(3,0),(25453421926925,0),(5,0),(3,0),(1121186725445,0),(11,0),(3,0),(5,0),(29429427032501,0),(3,0),(29085791285309,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(8282168383109,0),(13,0),(3,0),(5,0),(5208205719701,0),(3,0),(20568474769517,0),(17,0),(3,0),(7,0),(29001536569277,0),(3,0),(65,0),(5,0),(3,0),(23002349878493,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_535 : safe 1073396545 1070254080 2 535 48 :=
  scan_sound 1073396545 1070254080 2 535 [(5,0),(3,0),(7,0),(14743141623965,0),(3,0),(5,0),(4665149647133,0),(3,0),(19,0),(7,0),(3,0),(22884087408509,0),(13,0),(3,0),(155,0),(5,0),(3,0),(59966815423829,0),(34689873775373,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(8631862308653,0),(19,0),(3,0),(52363863404453,0),(5,0),(3,0),(68745470337269,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(64971692721101,0),(3,0),(23901244829045,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_631 : safe 1073396545 1070254080 2 631 26 :=
  scan_sound 1073396545 1070254080 2 631 [(20566926538805,0),(3,0),(5,0),(7,0),(3,0),(6049299678917,0),(47999635039709,0),(3,0),(11640057147605,0),(11,0),(3,0),(1235,0),(5,0),(3,0),(65,0),(91154027638637,0),(3,0),(5,0),(23,0),(3,0),(11,0),(38330257742213,0),(3,0),(61094820130637,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1073396545 1070254080 2 := block (n:=314) (join (join z_1_1_2_1_12_55 (join z_1_1_2_1_12_151 z_1_1_2_1_12_247)) (join (join z_1_1_2_1_12_343 z_1_1_2_1_12_439) (join z_1_1_2_1_12_535 z_1_1_2_1_12_631))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_55 : safe 1073396545 1070254080 3 55 48 :=
  scan_sound 1073396545 1070254080 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_151 : safe 1073396545 1070254080 3 151 48 :=
  scan_sound 1073396545 1070254080 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_247 : safe 1073396545 1070254080 3 247 48 :=
  scan_sound 1073396545 1070254080 3 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_343 : safe 1073396545 1070254080 3 343 48 :=
  scan_sound 1073396545 1070254080 3 343 [(7,0),(3,0),(7952226086326903,0),(2791569993549761,0),(3,0),(3606161174557477,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(9867786849366617,0),(3,0),(13,0),(95,0),(3,0),(5647707276468667,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(4529208573237233,0),(3,0),(265,0),(13,0),(3,0),(11,0),(3702384151509341,0),(3,0),(7,0),(5,0),(3,0),(8281330787154751,0),(65,0),(3,0),(5,0),(7,0),(3,0),(11574907551495403,0),(155,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_439 : safe 1073396545 1070254080 3 439 48 :=
  scan_sound 1073396545 1070254080 3 439 [(3375169761778931,0),(3,0),(11951966603059927,0),(5,0),(3,0),(13134841719913861,0),(11,0),(3,0),(5,0),(242311108255373,0),(3,0),(992669609238577,0),(65,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(5082881529785371,0),(13,0),(3,0),(5,0),(17866825042764323,0),(3,0),(11984076585789703,0),(17,0),(3,0),(7,0),(65,0),(3,0),(1301604875059507,0),(5,0),(3,0),(24309306190531681,0),(7,0),(3,0),(5,0),(11,0),(3,0),(25234315464319693,0),(11022483582349607,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_535 : safe 1073396545 1070254080 3 535 48 :=
  scan_sound 1073396545 1070254080 3 535 [(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(31635441973193663,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(29745228074894287,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(65,0),(3,0),(7,0),(11,0),(3,0),(28073458287079783,0),(19,0),(3,0),(65,0),(5,0),(3,0),(1273823636664211,0),(26393352024798749,0),(3,0),(5,0),(95,0),(3,0),(13,0),(265,0),(3,0),(13300982164734253,0),(2015,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_631 : safe 1073396545 1070254080 3 631 26 :=
  scan_sound 1073396545 1070254080 3 631 [(6637324993612211,0),(3,0),(5,0),(7,0),(3,0),(28720742013084229,0),(115,0),(3,0),(24075743829142723,0),(11,0),(3,0),(39556859965249777,0),(5,0),(3,0),(265,0),(24908894438030201,0),(3,0),(5,0),(23,0),(3,0),(11,0),(10152356178456677,0),(3,0),(3491924119368073,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1073396545 1070254080 3 := block (n:=314) (join (join z_1_1_2_1_13_55 (join z_1_1_2_1_13_151 z_1_1_2_1_13_247)) (join (join z_1_1_2_1_13_343 z_1_1_2_1_13_439) (join z_1_1_2_1_13_535 z_1_1_2_1_13_631))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_55 : safe 1073396545 1070254080 4 55 48 :=
  scan_sound 1073396545 1070254080 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_151 : safe 1073396545 1070254080 4 151 24 :=
  scan_sound 1073396545 1070254080 4 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1073396545 1070254080 4 := block (n:=72) (join z_1_1_2_1_14_55 z_1_1_2_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_55 : safe 1073396545 1070254080 5 55 14 :=
  scan_sound 1073396545 1070254080 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1073396545 1070254080 5 := block (n:=14) z_1_1_2_1_15_55 (by decide)
private lemma b_1_1_2_1_16 : barrier 1073396545 1070254080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1073396545 1070254080 [] := by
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
private lemma z_1_1_2_1_21_55 : safe 56890016885 56743285760 1 55 48 :=
  scan_sound 56890016885 56743285760 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_151 : safe 56890016885 56743285760 1 151 48 :=
  scan_sound 56890016885 56743285760 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_247 : safe 56890016885 56743285760 1 247 48 :=
  scan_sound 56890016885 56743285760 1 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_343 : safe 56890016885 56743285760 1 343 48 :=
  scan_sound 56890016885 56743285760 1 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(204674522581,0),(3,0),(4324317994433,0),(13,0),(3,0),(11,0),(2045,0),(3,0),(7,0),(5,0),(3,0),(3051351832187,0),(4081633424189,0),(3,0),(5,0),(7,0),(3,0),(4753848398591,0),(155,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_439 : safe 56890016885 56743285760 1 439 48 :=
  scan_sound 56890016885 56743285760 1 439 [(1955328314167,0),(3,0),(3005010341987,0),(5,0),(3,0),(1115604520337,0),(11,0),(3,0),(5,0),(3910641643849,0),(3,0),(5090400707477,0),(4917472344287,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(1140977101007,0),(13,0),(3,0),(5,0),(4926248100359,0),(3,0),(816593599667,0),(17,0),(3,0),(7,0),(548964502187,0),(3,0),(186044586743,0),(5,0),(3,0),(2305136278757,0),(7,0),(3,0),(5,0),(11,0),(3,0),(4088303577353,0),(5537666162067,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_535 : safe 56890016885 56743285760 1 535 48 :=
  scan_sound 56890016885 56743285760 1 535 [(5,0),(3,0),(7,0),(2760344727493,0),(3,0),(5,0),(2634671612411,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(4447664664683,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(2995769091345,0),(3,0),(7,0),(11,0),(3,0),(1495972390739,0),(19,0),(3,0),(5589203067137,0),(5,0),(3,0),(5445800859287,0),(5772858847673,0),(3,0),(5,0),(95,0),(3,0),(13,0),(5401478479997,0),(3,0),(2565788781737,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_631 : safe 56890016885 56743285760 1 631 48 :=
  scan_sound 56890016885 56743285760 1 631 [(6069174565495,0),(3,0),(5,0),(7,0),(3,0),(7004687696081,0),(115,0),(3,0),(6114416996711,0),(11,0),(3,0),(1741852851413,0),(5,0),(3,0),(4860083041547,0),(2264064778957,0),(3,0),(5,0),(23,0),(3,0),(11,0),(2617407527601,0),(3,0),(7469628256829,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(787967110123,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(2632727547677,0),(3,0),(23,0),(5,0),(3,0),(7802287769567,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_727 : safe 56890016885 56743285760 1 727 24 :=
  scan_sound 56890016885 56743285760 1 727 [(65,0),(3,0),(17,0),(8144092817669,0),(3,0),(11,0),(1669557115707,0),(3,0),(155,0),(5,0),(3,0),(7,0),(3078583125439,0),(3,0),(5,0),(3572712392045,0),(3,0),(3632255490329,0),(7,0),(3,0),(13,0),(5567452665937,0),(3,0),(3853257382109,0)] (by decide)
private lemma b_1_1_2_1_21 : barrier 56890016885 56743285760 1 := block (n:=360) (join (join (join z_1_1_2_1_21_55 z_1_1_2_1_21_151) (join z_1_1_2_1_21_247 z_1_1_2_1_21_343)) (join (join z_1_1_2_1_21_439 z_1_1_2_1_21_535) (join z_1_1_2_1_21_631 z_1_1_2_1_21_727))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_55 : safe 56890016885 56743285760 2 55 48 :=
  scan_sound 56890016885 56743285760 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_151 : safe 56890016885 56743285760 2 151 48 :=
  scan_sound 56890016885 56743285760 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_247 : safe 56890016885 56743285760 2 247 48 :=
  scan_sound 56890016885 56743285760 2 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_343 : safe 56890016885 56743285760 2 343 48 :=
  scan_sound 56890016885 56743285760 2 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1105495002525945,0),(17,0),(3,0),(5,0),(155,0),(3,0),(453331308922161,0),(13,0),(3,0),(11,0),(2045,0),(3,0),(7,0),(5,0),(3,0),(65,0),(303462382153657,0),(3,0),(5,0),(7,0),(3,0),(1087930431098801,0),(888463891501297,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_439 : safe 56890016885 56743285760 2 439 48 :=
  scan_sound 56890016885 56743285760 2 439 [(155,0),(3,0),(1520017179157881,0),(5,0),(3,0),(346528397668305,0),(11,0),(3,0),(5,0),(756183738020737,0),(3,0),(1158214618353897,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(2006458068366097,0),(13,0),(3,0),(5,0),(1203593208127201,0),(3,0),(1399979197647449,0),(17,0),(3,0),(7,0),(2680358604266089,0),(3,0),(65,0),(5,0),(3,0),(2706687709185801,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_535 : safe 56890016885 56743285760 2 535 48 :=
  scan_sound 56890016885 56743285760 2 535 [(5,0),(3,0),(7,0),(2971202758037449,0),(3,0),(5,0),(727405814254153,0),(3,0),(19,0),(7,0),(3,0),(3200563817103145,0),(13,0),(3,0),(155,0),(5,0),(3,0),(2339765705861281,0),(2835428162775673,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(173791282801177,0),(19,0),(3,0),(43824121800625,0),(5,0),(3,0),(3823743501349313,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(693517011684409,0),(3,0),(2116586601008193,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_631 : safe 56890016885 56743285760 2 631 48 :=
  scan_sound 56890016885 56743285760 2 631 [(1900273429109761,0),(3,0),(5,0),(7,0),(3,0),(832014569214545,0),(964298188122121,0),(3,0),(2979494757015073,0),(11,0),(3,0),(1235,0),(5,0),(3,0),(65,0),(781181544389977,0),(3,0),(5,0),(23,0),(3,0),(11,0),(3704377702066705,0),(3,0),(5117576350257593,0),(7,0),(3,0),(1367110666095065,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(2173735694609289,0),(19,0),(3,0),(7,0),(629566050991225,0),(3,0),(23,0),(5,0),(3,0),(189604785240561,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_727 : safe 56890016885 56743285760 2 727 24 :=
  scan_sound 56890016885 56743285760 2 727 [(3784767958362817,0),(3,0),(17,0),(95,0),(3,0),(11,0),(5628434961448393,0),(3,0),(1595098956537057,0),(5,0),(3,0),(7,0),(2737294900274737,0),(3,0),(5,0),(65,0),(3,0),(4517582576147233,0),(7,0),(3,0),(13,0),(155,0),(3,0),(1161831145446905,0)] (by decide)
private lemma b_1_1_2_1_22 : barrier 56890016885 56743285760 2 := block (n:=360) (join (join (join z_1_1_2_1_22_55 z_1_1_2_1_22_151) (join z_1_1_2_1_22_247 z_1_1_2_1_22_343)) (join (join z_1_1_2_1_22_439 z_1_1_2_1_22_535) (join z_1_1_2_1_22_631 z_1_1_2_1_22_727))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_55 : safe 56890016885 56743285760 3 55 48 :=
  scan_sound 56890016885 56743285760 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_151 : safe 56890016885 56743285760 3 151 48 :=
  scan_sound 56890016885 56743285760 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_247 : safe 56890016885 56743285760 3 247 15 :=
  scan_sound 56890016885 56743285760 3 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_1_23 : barrier 56890016885 56743285760 3 := block (n:=111) (join z_1_1_2_1_23_55 (join z_1_1_2_1_23_151 z_1_1_2_1_23_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_24_55 : safe 56890016885 56743285760 4 55 18 :=
  scan_sound 56890016885 56743285760 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_2_1_24 : barrier 56890016885 56743285760 4 := block (n:=18) z_1_1_2_1_24_55 (by decide)
private lemma b_1_1_2_1_25 : barrier 56890016885 56743285760 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_26 : barrier 56890016885 56743285760 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_2 : certified 56890016885 56743285760 [] := by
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

private lemma row_1_1_2_1 : certified 20252765 19819520 [53] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase (fun _ => quick 202534754861 (by decide)) (takeCase (fun _ => quick 6009183761689 (by decide)) (takeCase (fun _ => quick 978261000030677 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_55 : safe 33275292895 33211321920 1 55 48 :=
  scan_sound 33275292895 33211321920 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_151 : safe 33275292895 33211321920 1 151 48 :=
  scan_sound 33275292895 33211321920 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_247 : safe 33275292895 33211321920 1 247 48 :=
  scan_sound 33275292895 33211321920 1 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_343 : safe 33275292895 33211321920 1 343 48 :=
  scan_sound 33275292895 33211321920 1 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_439 : safe 33275292895 33211321920 1 439 48 :=
  scan_sound 33275292895 33211321920 1 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(1966123722883,0),(2181063790769,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_535 : safe 33275292895 33211321920 1 535 48 :=
  scan_sound 33275292895 33211321920 1 535 [(5,0),(3,0),(7,0),(1364685215639,0),(3,0),(5,0),(2119271599145,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(2756681957881,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(1534271625563,0),(3,0),(7,0),(11,0),(3,0),(3657760976113,0),(19,0),(3,0),(2290528936363,0),(5,0),(3,0),(2268583410781,0),(1342611136019,0),(3,0),(5,0),(95,0),(3,0),(13,0),(2744252680703,0),(3,0),(2115588724579,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_631 : safe 33275292895 33211321920 1 631 48 :=
  scan_sound 33275292895 33211321920 1 631 [(980287232765,0),(3,0),(5,0),(7,0),(3,0),(4132452727195,0),(115,0),(3,0),(628592857933,0),(11,0),(3,0),(4288492618183,0),(5,0),(3,0),(1020036678361,0),(266665874543,0),(3,0),(5,0),(23,0),(3,0),(11,0),(85382767163,0),(3,0),(3391960670143,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(4180887824249,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(1019958164831,0),(3,0),(23,0),(5,0),(3,0),(3323359116661,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_727 : safe 33275292895 33211321920 1 727 48 :=
  scan_sound 33275292895 33211321920 1 727 [(65,0),(3,0),(17,0),(1626992813015,0),(3,0),(11,0),(2880720907241,0),(3,0),(155,0),(5,0),(3,0),(7,0),(4120123684373,0),(3,0),(5,0),(4122846099023,0),(3,0),(2321816661811,0),(7,0),(3,0),(13,0),(4302192535451,0),(3,0),(2558045626015,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(2460398169689,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(3822635929891,0),(4746958995281,0),(3,0),(5,0),(19,0),(3,0),(5054164956943,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_823 : safe 33275292895 33211321920 1 823 48 :=
  scan_sound 33275292895 33211321920 1 823 [(1107224765117,0),(3,0),(115,0),(1873143043511,0),(3,0),(7,0),(5,0),(3,0),(679118539021,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(2051401107503,0),(3,0),(65,0),(1877008465601,0),(3,0),(1498681537861,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(5089451843879,0),(3,0),(3756001136971,0),(65,0),(3,0),(2925389945341,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(1540866605105,0),(3,0),(95,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_919 : safe 33275292895 33211321920 1 919 48 :=
  scan_sound 33275292895 33211321920 1 919 [(115,0),(3,0),(13,0),(5,0),(3,0),(155,0),(7,0),(3,0),(5,0),(1741655995043,0),(3,0),(2343816206695,0),(23,0),(3,0),(3326189684857,0),(13,0),(3,0),(265,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(2452630751117,0),(3,0),(1739801648497,0),(7,0),(3,0),(1662708047275,0),(11,0),(3,0),(4414011426781,0),(5,0),(3,0),(23,0),(155,0),(3,0),(5,0),(4350856764287,0),(3,0),(7,0),(17,0),(3,0),(19,0),(1568476637771,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_1015 : safe 33275292895 33211321920 1 1015 13 :=
  scan_sound 33275292895 33211321920 1 1015 [(5,0),(3,0),(4734592078561,0),(704060873207,0),(3,0),(5,0),(13,0),(3,0),(3172857369805,0),(6190365714563,0),(3,0),(17,0),(65,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 33275292895 33211321920 1 := block (n:=493) (join (join (join z_1_1_2_2_11_55 z_1_1_2_2_11_151) (join z_1_1_2_2_11_247 (join z_1_1_2_2_11_343 z_1_1_2_2_11_439))) (join (join z_1_1_2_2_11_535 (join z_1_1_2_2_11_631 z_1_1_2_2_11_727)) (join z_1_1_2_2_11_823 (join z_1_1_2_2_11_919 z_1_1_2_2_11_1015)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_55 : safe 33275292895 33211321920 2 55 48 :=
  scan_sound 33275292895 33211321920 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_151 : safe 33275292895 33211321920 2 151 48 :=
  scan_sound 33275292895 33211321920 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_247 : safe 33275292895 33211321920 2 247 48 :=
  scan_sound 33275292895 33211321920 2 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_343 : safe 33275292895 33211321920 2 343 48 :=
  scan_sound 33275292895 33211321920 2 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_439 : safe 33275292895 33211321920 2 439 48 :=
  scan_sound 33275292895 33211321920 2 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(4805,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_535 : safe 33275292895 33211321920 2 535 48 :=
  scan_sound 33275292895 33211321920 2 535 [(5,0),(3,0),(7,0),(943020524921603,0),(3,0),(5,0),(1955835403958339,0),(3,0),(19,0),(7,0),(3,0),(85105981545827,0),(13,0),(3,0),(155,0),(5,0),(3,0),(2015770419764747,0),(4290429458963,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(1624993179551603,0),(19,0),(3,0),(635882796789179,0),(5,0),(3,0),(403929088280939,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(1633457683888979,0),(3,0),(1714360185860267,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_631 : safe 33275292895 33211321920 2 631 48 :=
  scan_sound 33275292895 33211321920 2 631 [(337292496782123,0),(3,0),(5,0),(7,0),(3,0),(2286190555312283,0),(2338007511447875,0),(3,0),(2629680216901259,0),(11,0),(3,0),(1235,0),(5,0),(3,0),(65,0),(351068323904435,0),(3,0),(5,0),(23,0),(3,0),(11,0),(2517363305189531,0),(3,0),(1386198120050963,0),(7,0),(3,0),(552397832625587,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(29172465744899,0),(19,0),(3,0),(7,0),(734647730606099,0),(3,0),(23,0),(5,0),(3,0),(3341374297186235,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_727 : safe 33275292895 33211321920 2 727 48 :=
  scan_sound 33275292895 33211321920 2 727 [(2784582671748011,0),(3,0),(17,0),(95,0),(3,0),(11,0),(3256902472382339,0),(3,0),(1261532991137483,0),(5,0),(3,0),(7,0),(2254822207525883,0),(3,0),(5,0),(65,0),(3,0),(909847866250955,0),(7,0),(3,0),(13,0),(155,0),(3,0),(2052575234967443,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(1232494483706147,0),(3,0),(7,0),(13,0),(3,0),(989569902990467,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(155,0),(3,0),(5,0),(19,0),(3,0),(3614536348617203,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_823 : safe 33275292895 33211321920 2 823 48 :=
  scan_sound 33275292895 33211321920 2 823 [(180900599142827,0),(3,0),(3539698364460371,0),(2546166899330051,0),(3,0),(7,0),(5,0),(3,0),(1990709248417163,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(3190375408543667,0),(3,0),(4002995023714187,0),(467959121480531,0),(3,0),(3392598897741083,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(2435445995736035,0),(3,0),(95,0),(4577495271548963,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(3893511185238707,0),(3,0),(1487259893948795,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_919 : safe 33275292895 33211321920 2 919 48 :=
  scan_sound 33275292895 33211321920 2 919 [(1235,0),(3,0),(13,0),(5,0),(3,0),(1545517233264923,0),(7,0),(3,0),(5,0),(3040204646417387,0),(3,0),(365908367670563,0),(23,0),(3,0),(140958766360547,0),(13,0),(3,0),(2556454156908107,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(5019776667300683,0),(3,0),(65,0),(7,0),(3,0),(3964206623804795,0),(11,0),(3,0),(5188880781835307,0),(5,0),(3,0),(23,0),(65,0),(3,0),(5,0),(2015,0),(3,0),(7,0),(17,0),(3,0),(19,0),(3851854943146043,0),(3,0),(4662878091114035,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_1015 : safe 33275292895 33211321920 2 1015 13 :=
  scan_sound 33275292895 33211321920 2 1015 [(5,0),(3,0),(1185147735740819,0),(3692409275420867,0),(3,0),(5,0),(13,0),(3,0),(5828940052814027,0),(95,0),(3,0),(17,0),(3386199114399035,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 33275292895 33211321920 2 := block (n:=493) (join (join (join z_1_1_2_2_12_55 z_1_1_2_2_12_151) (join z_1_1_2_2_12_247 (join z_1_1_2_2_12_343 z_1_1_2_2_12_439))) (join (join z_1_1_2_2_12_535 (join z_1_1_2_2_12_631 z_1_1_2_2_12_727)) (join z_1_1_2_2_12_823 (join z_1_1_2_2_12_919 z_1_1_2_2_12_1015)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_55 : safe 33275292895 33211321920 3 55 48 :=
  scan_sound 33275292895 33211321920 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_151 : safe 33275292895 33211321920 3 151 48 :=
  scan_sound 33275292895 33211321920 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_247 : safe 33275292895 33211321920 3 247 35 :=
  scan_sound 33275292895 33211321920 3 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 33275292895 33211321920 3 := block (n:=131) (join z_1_1_2_2_13_55 (join z_1_1_2_2_13_151 z_1_1_2_2_13_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_55 : safe 33275292895 33211321920 4 55 23 :=
  scan_sound 33275292895 33211321920 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 33275292895 33211321920 4 := block (n:=23) z_1_1_2_2_14_55 (by decide)
private lemma b_1_1_2_2_15 : barrier 33275292895 33211321920 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 33275292895 33211321920 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 33275292895 33211321920 [] := by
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

private lemma row_1_1_2_2 : certified 627835715 615024480 [53] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 324733002799 (by decide)) (takeCase (fun _ => quick 8128370084531 (by decide)) (takeCase (fun _ => quick 195032456774695 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [53] := branch (takeCase (fun _ => quick 2987190532379 (by decide)) (takeCase (fun _ => quick 266523307192143 (by decide)) (takeCase (fun _ => quick 16696784047858931 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [53] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_6 : certified 579819467352515 568007089172320 [53] := branch (takeCase (fun _ => quick 5718979287521243 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 53] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_1_3_1 : certified 465813595 455884800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [53] := branch (takeCase (fun _ => quick 3445 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_5 : certified 430188637067995 421457747558400 [53] := branch (takeCase (fun _ => quick 5035 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 53] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [53] := branch (takeCase (fun _ => quick 60966614645 (by decide)) (takeCase (fun _ => quick 2145352448321 (by decide)) (takeCase (fun _ => quick 244029362326109 (by decide)) (takeCase (fun _ => quick 4027976294886025 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [53] := branch (takeCase (fun _ => quick 1314297312491 (by decide)) (takeCase (fun _ => quick 155227274353183 (by decide)) (takeCase (fun _ => quick 229207848494339 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 319172214598835 312695516117600 [53] := branch (takeCase (fun _ => quick 3144794226148331 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 53] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 53] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [53] := branch (takeCase (fun _ => quick 9232581042725 (by decide)) (takeCase (fun _ => quick 1101679032779825 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [53] := branch (takeCase (fun _ => quick 1443999090292091 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 53] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 53] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [31, 53] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 53] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_55 : safe 886718885 884846592 1 55 48 :=
  scan_sound 886718885 884846592 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_151 : safe 886718885 884846592 1 151 48 :=
  scan_sound 886718885 884846592 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_247 : safe 886718885 884846592 1 247 48 :=
  scan_sound 886718885 884846592 1 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_343 : safe 886718885 884846592 1 343 48 :=
  scan_sound 886718885 884846592 1 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_439 : safe 886718885 884846592 1 439 48 :=
  scan_sound 886718885 884846592 1 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(70882615103,0),(13,0),(3,0),(5,0),(417784526839,0),(3,0),(282227075939,0),(17,0),(3,0),(7,0),(58870432987,0),(3,0),(104358008807,0),(5,0),(3,0),(87899454389,0),(7,0),(3,0),(5,0),(11,0),(3,0),(351033361433,0),(382455679555,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_535 : safe 886718885 884846592 1 535 48 :=
  scan_sound 886718885 884846592 1 535 [(5,0),(3,0),(7,0),(390489451669,0),(3,0),(5,0),(156922554667,0),(3,0),(19,0),(7,0),(3,0),(31,0),(13,0),(3,0),(320857265819,0),(5,0),(3,0),(95,0),(13,0),(3,0),(5,0),(415251246241,0),(3,0),(7,0),(11,0),(3,0),(507276922883,0),(19,0),(3,0),(447379281809,0),(5,0),(3,0),(33354382727,0),(55042119625,0),(3,0),(5,0),(19,0),(3,0),(13,0),(359116889293,0),(3,0),(58341601721,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_631 : safe 886718885 884846592 1 631 48 :=
  scan_sound 886718885 884846592 1 631 [(86509342567,0),(3,0),(5,0),(7,0),(3,0),(554432128097,0),(23,0),(3,0),(35836104023,0),(11,0),(3,0),(249073293989,0),(5,0),(3,0),(55807591739,0),(401609735197,0),(3,0),(5,0),(23,0),(3,0),(11,0),(303176797249,0),(3,0),(488986049165,0),(7,0),(3,0),(19,0),(5,0),(3,0),(13,0),(208049543707,0),(3,0),(5,0),(17,0),(3,0),(13,0),(19,0),(3,0),(7,0),(92816995693,0),(3,0),(23,0),(5,0),(3,0),(20639897423,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_727 : safe 886718885 884846592 1 727 48 :=
  scan_sound 886718885 884846592 1 727 [(13,0),(3,0),(17,0),(303925328341,0),(3,0),(11,0),(52285412971,0),(3,0),(31,0),(5,0),(3,0),(7,0),(398470062895,0),(3,0),(5,0),(534607907005,0),(3,0),(253190964521,0),(7,0),(3,0),(13,0),(59722388449,0),(3,0),(354762089261,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(609066068155,0),(3,0),(7,0),(13,0),(3,0),(19,0),(17,0),(3,0),(11,0),(5,0),(3,0),(57718867193,0),(245823002659,0),(3,0),(5,0),(19,0),(3,0),(453310213757,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_823 : safe 886718885 884846592 1 823 48 :=
  scan_sound 886718885 884846592 1 823 [(430664798887,0),(3,0),(23,0),(58813336693,0),(3,0),(7,0),(5,0),(3,0),(57958365335,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(98048228701,0),(3,0),(13,0),(136931159923,0),(3,0),(691935030719,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(618939966661,0),(3,0),(725109551729,0),(13,0),(3,0),(150157934183,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(23432694979,0),(3,0),(19,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_919 : safe 886718885 884846592 1 919 14 :=
  scan_sound 886718885 884846592 1 919 [(115,0),(3,0),(13,0),(5,0),(3,0),(155,0),(7,0),(3,0),(5,0),(266363722873,0),(3,0),(112078718597,0),(23,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 886718885 884846592 1 := block (n:=446) (join (join (join z_1_2_1_1_11_55 z_1_2_1_1_11_151) (join z_1_2_1_1_11_247 (join z_1_2_1_1_11_343 z_1_2_1_1_11_439))) (join (join z_1_2_1_1_11_535 z_1_2_1_1_11_631) (join z_1_2_1_1_11_727 (join z_1_2_1_1_11_823 z_1_2_1_1_11_919)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_55 : safe 886718885 884846592 2 55 48 :=
  scan_sound 886718885 884846592 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_151 : safe 886718885 884846592 2 151 48 :=
  scan_sound 886718885 884846592 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_247 : safe 886718885 884846592 2 247 48 :=
  scan_sound 886718885 884846592 2 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_343 : safe 886718885 884846592 2 343 48 :=
  scan_sound 886718885 884846592 2 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_439 : safe 886718885 884846592 2 439 48 :=
  scan_sound 886718885 884846592 2 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(115397024652961,0),(13,0),(3,0),(5,0),(22741896775537,0),(3,0),(96460408596073,0),(17,0),(3,0),(7,0),(15776904340345,0),(3,0),(13,0),(5,0),(3,0),(68671725974041,0),(7,0),(3,0),(5,0),(11,0),(3,0),(31,0),(13,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_535 : safe 886718885 884846592 2 535 48 :=
  scan_sound 886718885 884846592 2 535 [(5,0),(3,0),(7,0),(191242668059353,0),(3,0),(5,0),(41603610855769,0),(3,0),(19,0),(7,0),(3,0),(99321069801529,0),(13,0),(3,0),(31,0),(5,0),(3,0),(262843139179825,0),(236397921047689,0),(3,0),(5,0),(19,0),(3,0),(7,0),(11,0),(3,0),(53348955608617,0),(19,0),(3,0),(168257439072577,0),(5,0),(3,0),(253815973998673,0),(13,0),(3,0),(5,0),(13,0),(3,0),(13,0),(156692341126729,0),(3,0),(64549670652625,0),(19,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_631 : safe 886718885 884846592 2 631 48 :=
  scan_sound 886718885 884846592 2 631 [(118683666740881,0),(3,0),(5,0),(7,0),(3,0),(323176216977889,0),(219755257403161,0),(3,0),(183564924551857,0),(11,0),(3,0),(4693,0),(5,0),(3,0),(13,0),(126337021446505,0),(3,0),(5,0),(23,0),(3,0),(11,0),(364268119807393,0),(3,0),(31391193623497,0),(7,0),(3,0),(20590318284265,0),(5,0),(3,0),(13,0),(19,0),(3,0),(5,0),(17,0),(3,0),(362516470861465,0),(19,0),(3,0),(7,0),(109040279397001,0),(3,0),(23,0),(5,0),(3,0),(327493273871233,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_727 : safe 886718885 884846592 2 727 48 :=
  scan_sound 886718885 884846592 2 727 [(36368836258129,0),(3,0),(17,0),(19,0),(3,0),(11,0),(301913572654297,0),(3,0),(114842318449009,0),(5,0),(3,0),(7,0),(67942206026689,0),(3,0),(5,0),(13,0),(3,0),(125704053419953,0),(7,0),(3,0),(13,0),(31,0),(3,0),(516411884283913,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(529972066709689,0),(3,0),(7,0),(13,0),(3,0),(546513391386841,0),(17,0),(3,0),(11,0),(5,0),(3,0),(247,0),(31,0),(3,0),(5,0),(19,0),(3,0),(90370284859177,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_823 : safe 886718885 884846592 2 823 48 :=
  scan_sound 886718885 884846592 2 823 [(382241672877073,0),(3,0),(416592130637449,0),(376510534840729,0),(3,0),(7,0),(5,0),(3,0),(152671117228081,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(464666746814953,0),(3,0),(592637459079409,0),(251753933613001,0),(3,0),(658247941538209,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(561884082014137,0),(3,0),(19,0),(389609553246841,0),(3,0),(13,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(92016875561641,0),(3,0),(146699075579137,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_919 : safe 886718885 884846592 2 919 14 :=
  scan_sound 886718885 884846592 2 919 [(247,0),(3,0),(13,0),(5,0),(3,0),(708544957559713,0),(7,0),(3,0),(5,0),(449322167268433,0),(3,0),(192737311623481,0),(23,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 886718885 884846592 2 := block (n:=446) (join (join (join z_1_2_1_1_12_55 z_1_2_1_1_12_151) (join z_1_2_1_1_12_247 (join z_1_2_1_1_12_343 z_1_2_1_1_12_439))) (join (join z_1_2_1_1_12_535 z_1_2_1_1_12_631) (join z_1_2_1_1_12_727 (join z_1_2_1_1_12_823 z_1_2_1_1_12_919)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_55 : safe 886718885 884846592 3 55 48 :=
  scan_sound 886718885 884846592 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_151 : safe 886718885 884846592 3 151 48 :=
  scan_sound 886718885 884846592 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_247 : safe 886718885 884846592 3 247 48 :=
  scan_sound 886718885 884846592 3 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_343 : safe 886718885 884846592 3 343 48 :=
  scan_sound 886718885 884846592 3 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_439 : safe 886718885 884846592 3 439 48 :=
  scan_sound 886718885 884846592 3 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(6479186460704639,0),(13,0),(3,0),(5,0),(5466556871016679,0),(3,0),(33062542220038139,0),(17,0),(3,0),(7,0),(65,0),(3,0),(5618849075608247,0),(5,0),(3,0),(4527745260268877,0),(7,0),(3,0),(5,0),(11,0),(3,0),(72266746061273417,0),(21413145542296987,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_535 : safe 886718885 884846592 3 535 48 :=
  scan_sound 886718885 884846592 3 535 [(5,0),(3,0),(7,0),(13,0),(3,0),(5,0),(931471395928147,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(28456865574172451,0),(5,0),(3,0),(95,0),(13,0),(3,0),(5,0),(65,0),(3,0),(7,0),(11,0),(3,0),(34357616579748059,0),(19,0),(3,0),(65,0),(5,0),(3,0),(21769094153288087,0),(136936270203359833,0),(3,0),(5,0),(95,0),(3,0),(13,0),(265,0),(3,0),(105374361593897,0),(2015,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_631 : safe 886718885 884846592 3 631 48 :=
  scan_sound 886718885 884846592 3 631 [(168784126325381431,0),(3,0),(5,0),(7,0),(3,0),(125511039645753185,0),(115,0),(3,0),(30112503160506119,0),(11,0),(3,0),(18556912784271005,0),(5,0),(3,0),(265,0),(184212450278644357,0),(3,0),(5,0),(23,0),(3,0),(11,0),(32068992796975873,0),(3,0),(23036599369465685,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(196574449332927907,0),(3,0),(5,0),(17,0),(3,0),(13,0),(19,0),(3,0),(7,0),(22104632787688693,0),(3,0),(23,0),(5,0),(3,0),(265,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_727 : safe 886718885 884846592 3 727 29 :=
  scan_sound 886718885 884846592 3 727 [(65,0),(3,0),(17,0),(65,0),(3,0),(11,0),(43071424748204563,0),(3,0),(155,0),(5,0),(3,0),(7,0),(73068869614126159,0),(3,0),(5,0),(22294734726798181,0),(3,0),(187822956591818873,0),(7,0),(3,0),(13,0),(10001260720868833,0),(3,0),(39210565715159093,0),(5,0),(3,0),(19,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 886718885 884846592 3 := block (n:=365) (join (join (join z_1_2_1_1_13_55 z_1_2_1_1_13_151) (join z_1_2_1_1_13_247 z_1_2_1_1_13_343)) (join (join z_1_2_1_1_13_439 z_1_2_1_1_13_535) (join z_1_2_1_1_13_631 z_1_2_1_1_13_727))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_55 : safe 886718885 884846592 4 55 48 :=
  scan_sound 886718885 884846592 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_151 : safe 886718885 884846592 4 151 28 :=
  scan_sound 886718885 884846592 4 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 886718885 884846592 4 := block (n:=76) (join z_1_2_1_1_14_55 z_1_2_1_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_55 : safe 886718885 884846592 5 55 15 :=
  scan_sound 886718885 884846592 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 886718885 884846592 5 := block (n:=15) z_1_2_1_1_15_55 (by decide)
private lemma b_1_2_1_1_16 : barrier 886718885 884846592 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 886718885 884846592 [] := by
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_55 : safe 46996100905 46913255424 1 55 48 :=
  scan_sound 46996100905 46913255424 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_151 : safe 46996100905 46913255424 1 151 48 :=
  scan_sound 46996100905 46913255424 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_247 : safe 46996100905 46913255424 1 247 48 :=
  scan_sound 46996100905 46913255424 1 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_343 : safe 46996100905 46913255424 1 343 48 :=
  scan_sound 46996100905 46913255424 1 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_439 : safe 46996100905 46913255424 1 439 48 :=
  scan_sound 46996100905 46913255424 1 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_535 : safe 46996100905 46913255424 1 535 48 :=
  scan_sound 46996100905 46913255424 1 535 [(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(95,0),(13,0),(3,0),(5,0),(19956906016829,0),(3,0),(7,0),(11,0),(3,0),(4992136857175,0),(19,0),(3,0),(27089271237997,0),(5,0),(3,0),(3362081764939,0),(18385303868357,0),(3,0),(5,0),(19,0),(3,0),(13,0),(8784173255993,0),(3,0),(24181075436533,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_631 : safe 46996100905 46913255424 1 631 48 :=
  scan_sound 46996100905 46913255424 1 631 [(12503452286123,0),(3,0),(5,0),(7,0),(3,0),(12581673148669,0),(23,0),(3,0),(3563369046235,0),(11,0),(3,0),(21609113886385,0),(5,0),(3,0),(3538632547759,0),(24234485545289,0),(3,0),(5,0),(23,0),(3,0),(11,0),(5040831948125,0),(3,0),(18869792476153,0),(7,0),(3,0),(19,0),(5,0),(3,0),(13,0),(6929575836431,0),(3,0),(5,0),(17,0),(3,0),(13,0),(19,0),(3,0),(7,0),(1495261628249,0),(3,0),(23,0),(5,0),(3,0),(2882384867827,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_727 : safe 46996100905 46913255424 1 727 48 :=
  scan_sound 46996100905 46913255424 1 727 [(13,0),(3,0),(17,0),(26030897436449,0),(3,0),(11,0),(5324615643167,0),(3,0),(31,0),(5,0),(3,0),(7,0),(27068004371027,0),(3,0),(5,0),(11508304201577,0),(3,0),(28067558856613,0),(7,0),(3,0),(13,0),(235474530941,0),(3,0),(16053308659225,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(7716180665135,0),(3,0),(7,0),(13,0),(3,0),(19,0),(17,0),(3,0),(11,0),(5,0),(3,0),(4832000827957,0),(15414381933047,0),(3,0),(5,0),(19,0),(3,0),(6823272324649,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_823 : safe 46996100905 46913255424 1 823 48 :=
  scan_sound 46996100905 46913255424 1 823 [(19889845852907,0),(3,0),(23,0),(1450965762881,0),(3,0),(7,0),(5,0),(3,0),(5014511912731,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(33871584251273,0),(3,0),(13,0),(7781368313351,0),(3,0),(20108221996195,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(989719270481,0),(3,0),(26386756589773,0),(13,0),(3,0),(16827413860267,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(39899330021399,0),(3,0),(19,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_919 : safe 46996100905 46913255424 1 919 48 :=
  scan_sound 46996100905 46913255424 1 919 [(115,0),(3,0),(13,0),(5,0),(3,0),(155,0),(7,0),(3,0),(5,0),(37249419606965,0),(3,0),(31345527244561,0),(23,0),(3,0),(26443218093583,0),(13,0),(3,0),(53,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(36123686387867,0),(3,0),(6068666257111,0),(7,0),(3,0),(14485290541549,0),(11,0),(3,0),(25142063395531,0),(5,0),(3,0),(23,0),(31,0),(3,0),(5,0),(25740173383097,0),(3,0),(7,0),(17,0),(3,0),(19,0),(6894151076429,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_1015 : safe 46996100905 46913255424 1 1015 48 :=
  scan_sound 46996100905 46913255424 1 1015 [(5,0),(3,0),(9021335598823,0),(15221669127041,0),(3,0),(5,0),(13,0),(3,0),(28741667032411,0),(6944337497813,0),(3,0),(17,0),(65,0),(3,0),(7,0),(5,0),(3,0),(7370966330629,0),(10865301361223,0),(3,0),(5,0),(7,0),(3,0),(18362135049337,0),(19,0),(3,0),(11,0),(7506730347665,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(49919496885059,0),(3,0),(13,0),(32736090583001,0),(3,0),(13325669065621,0),(7,0),(3,0),(23,0),(5,0),(3,0),(5983571597449,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_1111 : safe 46996100905 46913255424 1 1111 12 :=
  scan_sound 46996100905 46913255424 1 1111 [(11,0),(3,0),(5,0),(13,0),(3,0),(19,0),(6927951048863,0),(3,0),(7,0),(1116605622773,0),(3,0),(11,0)] (by decide)
private lemma b_1_2_1_1_21 : barrier 46996100905 46913255424 1 := block (n:=540) (join (join (join z_1_2_1_1_21_55 (join z_1_2_1_1_21_151 z_1_2_1_1_21_247)) (join z_1_2_1_1_21_343 (join z_1_2_1_1_21_439 z_1_2_1_1_21_535))) (join (join z_1_2_1_1_21_631 (join z_1_2_1_1_21_727 z_1_2_1_1_21_823)) (join z_1_2_1_1_21_919 (join z_1_2_1_1_21_1015 z_1_2_1_1_21_1111)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_55 : safe 46996100905 46913255424 2 55 48 :=
  scan_sound 46996100905 46913255424 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_151 : safe 46996100905 46913255424 2 151 48 :=
  scan_sound 46996100905 46913255424 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_247 : safe 46996100905 46913255424 2 247 48 :=
  scan_sound 46996100905 46913255424 2 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_343 : safe 46996100905 46913255424 2 343 48 :=
  scan_sound 46996100905 46913255424 2 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_439 : safe 46996100905 46913255424 2 439 48 :=
  scan_sound 46996100905 46913255424 2 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_535 : safe 46996100905 46913255424 2 535 48 :=
  scan_sound 46996100905 46913255424 2 535 [(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(1866539576090765,0),(455635293754757,0),(3,0),(5,0),(19,0),(3,0),(7,0),(11,0),(3,0),(3218920126659749,0),(19,0),(3,0),(10734062439478877,0),(5,0),(3,0),(8611965972476717,0),(13,0),(3,0),(5,0),(13,0),(3,0),(13,0),(7242820967401541,0),(3,0),(10103594334862253,0),(19,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_631 : safe 46996100905 46913255424 2 631 48 :=
  scan_sound 46996100905 46913255424 2 631 [(16094718081507437,0),(3,0),(5,0),(7,0),(3,0),(5261368376598653,0),(12469214263590869,0),(3,0),(2551183649314829,0),(11,0),(3,0),(4693,0),(5,0),(3,0),(13,0),(5104359110882021,0),(3,0),(5,0),(23,0),(3,0),(11,0),(14807743052737853,0),(3,0),(17808501698160581,0),(7,0),(3,0),(8122325534004581,0),(5,0),(3,0),(13,0),(19,0),(3,0),(5,0),(17,0),(3,0),(22360421090543957,0),(19,0),(3,0),(7,0),(13672615257709445,0),(3,0),(23,0),(5,0),(3,0),(17744880822235037,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_727 : safe 46996100905 46913255424 2 727 48 :=
  scan_sound 46996100905 46913255424 2 727 [(10761699910025261,0),(3,0),(17,0),(19,0),(3,0),(11,0),(5218567781279381,0),(3,0),(24465682331687885,0),(5,0),(3,0),(7,0),(18515183428671197,0),(3,0),(5,0),(13,0),(3,0),(26571730523007245,0),(7,0),(3,0),(13,0),(31,0),(3,0),(23715569412109061,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(17500968683540213,0),(3,0),(7,0),(13,0),(3,0),(18944074072060565,0),(17,0),(3,0),(11,0),(5,0),(3,0),(247,0),(31,0),(3,0),(5,0),(19,0),(3,0),(27674673102358949,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_823 : safe 46996100905 46913255424 2 823 48 :=
  scan_sound 46996100905 46913255424 2 823 [(12631773716496365,0),(3,0),(19008123250399109,0),(13064557574668373,0),(3,0),(7,0),(5,0),(3,0),(165863401942925,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(630372918401381,0),(3,0),(27392593175414093,0),(14395593582797765,0),(3,0),(32402279790827837,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(27047724549908981,0),(3,0),(19,0),(25546131609692597,0),(3,0),(13,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(23875898483830565,0),(3,0),(14205838479323933,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_919 : safe 46996100905 46913255424 2 919 48 :=
  scan_sound 46996100905 46913255424 2 919 [(247,0),(3,0),(13,0),(5,0),(3,0),(22153691112731453,0),(7,0),(3,0),(5,0),(33791868620304173,0),(3,0),(24568923257777525,0),(23,0),(3,0),(36370857326163509,0),(13,0),(3,0),(17767203342162317,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(43653861964547213,0),(3,0),(13,0),(7,0),(3,0),(34839788396144477,0),(11,0),(3,0),(41937101941776941,0),(5,0),(3,0),(23,0),(13,0),(3,0),(5,0),(403,0),(3,0),(7,0),(17,0),(3,0),(19,0),(25614508343359517,0),(3,0),(23493683339972645,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_1015 : safe 46996100905 46913255424 2 1015 48 :=
  scan_sound 46996100905 46913255424 2 1015 [(5,0),(3,0),(3222645094037765,0),(13984324774134485,0),(3,0),(5,0),(13,0),(3,0),(36390253246140173,0),(19,0),(3,0),(17,0),(4160775059816477,0),(3,0),(7,0),(5,0),(3,0),(13,0),(5801377511572805,0),(3,0),(5,0),(7,0),(3,0),(9575420764419269,0),(40174706072801357,0),(3,0),(11,0),(13,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(22353123504422909,0),(3,0),(29777790494443349,0),(1758623333853317,0),(3,0),(37568087091553517,0),(7,0),(3,0),(3123996476239517,0),(5,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_1111 : safe 46996100905 46913255424 2 1111 12 :=
  scan_sound 46996100905 46913255424 2 1111 [(11,0),(3,0),(5,0),(17611043106071573,0),(3,0),(19,0),(31232224571691413,0),(3,0),(7,0),(59797054886299565,0),(3,0),(11,0)] (by decide)
private lemma b_1_2_1_1_22 : barrier 46996100905 46913255424 2 := block (n:=540) (join (join (join z_1_2_1_1_22_55 (join z_1_2_1_1_22_151 z_1_2_1_1_22_247)) (join z_1_2_1_1_22_343 (join z_1_2_1_1_22_439 z_1_2_1_1_22_535))) (join (join z_1_2_1_1_22_631 (join z_1_2_1_1_22_727 z_1_2_1_1_22_823)) (join z_1_2_1_1_22_919 (join z_1_2_1_1_22_1015 z_1_2_1_1_22_1111)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_23_55 : safe 46996100905 46913255424 3 55 48 :=
  scan_sound 46996100905 46913255424 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_23_151 : safe 46996100905 46913255424 3 151 48 :=
  scan_sound 46996100905 46913255424 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_23_247 : safe 46996100905 46913255424 3 247 22 :=
  scan_sound 46996100905 46913255424 3 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0)] (by decide)
private lemma b_1_2_1_1_23 : barrier 46996100905 46913255424 3 := block (n:=118) (join z_1_2_1_1_23_55 (join z_1_2_1_1_23_151 z_1_2_1_1_23_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_24_55 : safe 46996100905 46913255424 4 55 20 :=
  scan_sound 46996100905 46913255424 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_24 : barrier 46996100905 46913255424 4 := block (n:=20) z_1_2_1_1_24_55 (by decide)
private lemma b_1_2_1_1_25 : barrier 46996100905 46913255424 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_1_26 : barrier 46996100905 46913255424 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_2 : certified 46996100905 46913255424 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_2_1_1_21
  · exact b_1_2_1_1_22
  · exact b_1_2_1_1_23
  · exact b_1_2_1_1_24
  · exact b_1_2_1_1_25
  · exact b_1_2_1_1_26

private lemma row_1_2_1_1 : certified 16730545 16386048 [53] := branch (takeCase row_1_2_1_1_1 (takeCase row_1_2_1_1_2 (takeCase (fun _ => quick 418250939689 (by decide)) (takeCase (fun _ => quick 84942503534501 (by decide)) (takeCase (fun _ => quick 3378699951755185 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [53] := branch (takeCase (fun _ => quick 3873629311 (by decide)) (takeCase (fun _ => quick 441865066403 (by decide)) (takeCase (fun _ => quick 8838775261879 (by decide)) (takeCase (fun _ => quick 696578876700923 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [53] := branch (takeCase (fun _ => quick 4252653894079 (by decide)) (takeCase (fun _ => quick 65345630000867 (by decide)) (takeCase (fun _ => quick 10065728650612087 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [53] := branch (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_6 : certified 478981299117295 469607307720768 [53] := branch (takeCase (fun _ => quick 21029293404216319 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 53] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_55 : safe 20394534355 20388340224 1 55 48 :=
  scan_sound 20394534355 20388340224 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_151 : safe 20394534355 20388340224 1 151 48 :=
  scan_sound 20394534355 20388340224 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_247 : safe 20394534355 20388340224 1 247 48 :=
  scan_sound 20394534355 20388340224 1 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_343 : safe 20394534355 20388340224 1 343 48 :=
  scan_sound 20394534355 20388340224 1 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_439 : safe 20394534355 20388340224 1 439 48 :=
  scan_sound 20394534355 20388340224 1 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_535 : safe 20394534355 20388340224 1 535 48 :=
  scan_sound 20394534355 20388340224 1 535 [(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_631 : safe 20394534355 20388340224 1 631 48 :=
  scan_sound 20394534355 20388340224 1 631 [(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_727 : safe 20394534355 20388340224 1 727 48 :=
  scan_sound 20394534355 20388340224 1 727 [(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_823 : safe 20394534355 20388340224 1 823 48 :=
  scan_sound 20394534355 20388340224 1 823 [(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_919 : safe 20394534355 20388340224 1 919 48 :=
  scan_sound 20394534355 20388340224 1 919 [(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1015 : safe 20394534355 20388340224 1 1015 48 :=
  scan_sound 20394534355 20388340224 1 1015 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1111 : safe 20394534355 20388340224 1 1111 48 :=
  scan_sound 20394534355 20388340224 1 1111 [(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1207 : safe 20394534355 20388340224 1 1207 48 :=
  scan_sound 20394534355 20388340224 1 1207 [(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1303 : safe 20394534355 20388340224 1 1303 48 :=
  scan_sound 20394534355 20388340224 1 1303 [(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1399 : safe 20394534355 20388340224 1 1399 48 :=
  scan_sound 20394534355 20388340224 1 1399 [(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(31,0),(0,0),(3,0),(7,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1495 : safe 20394534355 20388340224 1 1495 48 :=
  scan_sound 20394534355 20388340224 1 1495 [(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17,0),(3,0),(37,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(29,0),(3,0),(23,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1591 : safe 20394534355 20388340224 1 1591 48 :=
  scan_sound 20394534355 20388340224 1 1591 [(37,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(23,0),(3,0),(0,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1687 : safe 20394534355 20388340224 1 1687 48 :=
  scan_sound 20394534355 20388340224 1 1687 [(7,0),(3,0),(19,0),(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(5,0),(3,0),(37,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(0,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1783 : safe 20394534355 20388340224 1 1783 48 :=
  scan_sound 20394534355 20388340224 1 1783 [(0,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(7,0),(3,0),(23,0),(17,0),(3,0),(0,0),(5,0),(3,0),(31,0),(0,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(0,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1879 : safe 20394534355 20388340224 1 1879 48 :=
  scan_sound 20394534355 20388340224 1 1879 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(31,0),(3,0),(5,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(0,0),(0,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_1975 : safe 20394534355 20388340224 1 1975 48 :=
  scan_sound 20394534355 20388340224 1 1975 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(43,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(0,0),(3,0),(11,0),(29,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_2071 : safe 20394534355 20388340224 1 2071 48 :=
  scan_sound 20394534355 20388340224 1 2071 [(19,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_2167 : safe 20394534355 20388340224 1 2167 48 :=
  scan_sound 20394534355 20388340224 1 2167 [(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(0,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(0,0),(3,0),(0,0),(47,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(37,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_2263 : safe 20394534355 20388340224 1 2263 48 :=
  scan_sound 20394534355 20388340224 1 2263 [(31,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(43,0),(0,0),(3,0),(5,0),(0,0),(3,0),(29,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_2359 : safe 20394534355 20388340224 1 2359 48 :=
  scan_sound 20394534355 20388340224 1 2359 [(7,0),(3,0),(17,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(29,0),(3,0),(0,0),(19,0),(3,0),(0,0),(41,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(31,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_2455 : safe 20394534355 20388340224 1 2455 48 :=
  scan_sound 20394534355 20388340224 1 2455 [(5,0),(3,0),(0,0),(23,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(0,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(17,0),(3,0),(43,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_2551 : safe 20394534355 20388340224 1 2551 48 :=
  scan_sound 20394534355 20388340224 1 2551 [(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(11,0),(3,0),(17,0),(7,0),(3,0),(31,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(7,0),(23,0),(3,0),(19,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(43,0),(3,0),(37,0),(11,0),(3,0),(0,0),(5,0),(3,0),(7,0),(19,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_2647 : safe 20394534355 20388340224 1 2647 48 :=
  scan_sound 20394534355 20388340224 1 2647 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(37,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_2743 : safe 20394534355 20388340224 1 2743 48 :=
  scan_sound 20394534355 20388340224 1 2743 [(13,0),(3,0),(41,0),(0,0),(3,0),(0,0),(5,0),(3,0),(31,0),(11,0),(3,0),(5,0),(0,0),(3,0),(17,0),(47,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(53,0),(3,0),(29,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_2839 : safe 20394534355 20388340224 1 2839 48 :=
  scan_sound 20394534355 20388340224 1 2839 [(17,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(47,0),(19,0),(3,0),(13,0),(5,0),(3,0),(0,0),(43,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(41,0),(3,0),(5,0),(0,0),(3,0),(23,0),(37,0),(3,0),(0,0),(29,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_2935 : safe 20394534355 20388340224 1 2935 48 :=
  scan_sound 20394534355 20388340224 1 2935 [(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(11,0),(19,0),(3,0),(29,0),(7,0),(3,0),(41,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(31,0),(3,0),(0,0),(23,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3031 : safe 20394534355 20388340224 1 3031 48 :=
  scan_sound 20394534355 20388340224 1 3031 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(11,0),(0,0),(3,0),(43,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(37,0),(7,0),(3,0),(17,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(19,0),(3,0),(7,0),(29,0),(3,0),(13,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3127 : safe 20394534355 20388340224 1 3127 48 :=
  scan_sound 20394534355 20388340224 1 3127 [(53,0),(3,0),(31,0),(13,0),(3,0),(0,0),(43,0),(3,0),(7,0),(5,0),(3,0),(47,0),(23,0),(3,0),(5,0),(7,0),(3,0),(29,0),(0,0),(3,0),(0,0),(0,0),(3,0),(19,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(31,0),(3,0),(23,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3223 : safe 20394534355 20388340224 1 3223 48 :=
  scan_sound 20394534355 20388340224 1 3223 [(11,0),(3,0),(7,0),(0,0),(3,0),(53,0),(5,0),(3,0),(41,0),(7,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(29,0),(3,0),(17,0),(7,0),(3,0),(19,0),(11,0),(3,0),(37,0),(5,0),(3,0),(5959071942349,0),(13,0),(3,0),(5,0),(47243603766677,0),(3,0),(7,0),(51398153491511,0),(3,0),(31,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3319 : safe 20394534355 20388340224 1 3319 48 :=
  scan_sound 20394534355 20388340224 1 3319 [(11975115402161,0),(3,0),(37394869705381,0),(5,0),(3,0),(4266169977031,0),(28843414415597,0),(3,0),(5,0),(47,0),(3,0),(13,0),(19,0),(3,0),(31,0),(17,0),(3,0),(7,0),(5,0),(3,0),(9851680713817,0),(48167538825191,0),(3,0),(5,0),(7,0),(3,0),(54241032189397,0),(46953873156419,0),(3,0),(11,0),(31,0),(3,0),(17,0),(5,0),(3,0),(6471054159187,0),(53,0),(3,0),(5,0),(43,0),(3,0),(19,0),(41,0),(3,0),(5621380289545,0),(7,0),(3,0),(8117704695979,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3415 : safe 20394534355 20388340224 1 3415 48 :=
  scan_sound 20394534355 20388340224 1 3415 [(5,0),(3,0),(13,0),(11,0),(3,0),(5,0),(23,0),(3,0),(47,0),(33657048997295,0),(3,0),(7,0),(19,0),(3,0),(11,0),(5,0),(3,0),(115,0),(7,0),(3,0),(5,0),(247,0),(3,0),(35589538660315,0),(47195884427201,0),(3,0),(2567499037237,0),(10159367819171,0),(3,0),(23,0),(5,0),(3,0),(7,0),(59,0),(3,0),(5,0),(11,0),(3,0),(68689576905613,0),(7,0),(3,0),(13,0),(9228923037269,0),(3,0),(31,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3511 : safe 20394534355 20388340224 1 3511 48 :=
  scan_sound 20394534355 20388340224 1 3511 [(53074040658545,0),(3,0),(5,0),(64389094475219,0),(3,0),(7,0),(13,0),(3,0),(71047150081,0),(12754946336015,0),(3,0),(589,0),(5,0),(3,0),(10817391492541,0),(23,0),(3,0),(5,0),(57481154653061,0),(3,0),(53,0),(11,0),(3,0),(36749444569147,0),(907069292321,0),(3,0),(7,0),(5,0),(3,0),(43,0),(19,0),(3,0),(5,0),(7,0),(3,0),(22079647385107,0),(36454161807929,0),(3,0),(17,0),(37,0),(3,0),(45234381478735,0),(5,0),(3,0),(59,0),(13,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3607 : safe 20394534355 20388340224 1 3607 48 :=
  scan_sound 20394534355 20388340224 1 3607 [(40160805156305,0),(3,0),(23,0),(13,0),(3,0),(62422088504551,0),(7,0),(3,0),(71406183121249,0),(5,0),(3,0),(19,0),(10933779584489,0),(3,0),(5,0),(60688787386763,0),(3,0),(11,0),(49040469969893,0),(3,0),(7,0),(41,0),(3,0),(13,0),(5,0),(3,0),(11275507274485,0),(7,0),(3,0),(5,0),(19,0),(3,0),(36191445032977,0),(49854207420191,0),(3,0),(19521819239539,0),(13,0),(3,0),(29,0),(5,0),(3,0),(7,0),(13,0),(3,0),(5,0),(15235569243575,0),(3,0),(34248657387979,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3703 : safe 20394534355 20388340224 1 3703 48 :=
  scan_sound 20394534355 20388340224 1 3703 [(7,0),(3,0),(11,0),(265,0),(3,0),(47,0),(5,0),(3,0),(155,0),(61,0),(3,0),(5,0),(33430108402505,0),(3,0),(7,0),(7910995621355,0),(3,0),(37,0),(14698943728709,0),(3,0),(19,0),(5,0),(3,0),(23,0),(11,0),(3,0),(5,0),(13,0),(3,0),(19,0),(53,0),(3,0),(40733222052721,0),(65,0),(3,0),(7,0),(5,0),(3,0),(8371998054061,0),(19,0),(3,0),(5,0),(7,0),(3,0),(17,0),(15690435109655,0),(3,0),(48714271640107,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3799 : safe 20394534355 20388340224 1 3799 48 :=
  scan_sound 20394534355 20388340224 1 3799 [(29,0),(3,0),(11964682853509,0),(5,0),(3,0),(13,0),(37,0),(3,0),(5,0),(11,0),(3,0),(13,0),(148059560105,0),(3,0),(43,0),(7,0),(3,0),(6349398932671,0),(5,0),(3,0),(11,0),(23,0),(3,0),(5,0),(13,0),(3,0),(29358905605045,0),(31482065918243,0),(3,0),(7,0),(17,0),(3,0),(23,0),(5,0),(3,0),(53,0),(7,0),(3,0),(5,0),(51098989042043,0),(3,0),(78589893946735,0),(11,0),(3,0),(13,0),(4092863726711,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3895 : safe 20394534355 20388340224 1 3895 48 :=
  scan_sound 20394534355 20388340224 1 3895 [(5,0),(3,0),(7,0),(47,0),(3,0),(5,0),(1585596677933,0),(3,0),(30018072455041,0),(7,0),(3,0),(27833860801891,0),(14788078421513,0),(3,0),(54831000635197,0),(5,0),(3,0),(4272348515359,0),(43984431383813,0),(3,0),(5,0),(31,0),(3,0),(7,0),(35589337144481,0),(3,0),(15298303633429,0),(11,0),(3,0),(59,0),(5,0),(3,0),(37,0),(17,0),(3,0),(5,0),(31,0),(3,0),(11,0),(29,0),(3,0),(41,0),(23,0),(3,0),(7,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_3991 : safe 20394534355 20388340224 1 3991 48 :=
  scan_sound 20394534355 20388340224 1 3991 [(13,0),(3,0),(5,0),(7,0),(3,0),(23,0),(13,0),(3,0),(51187884465889,0),(19,0),(3,0),(47044860587971,0),(5,0),(3,0),(14983631790493,0),(32320151225099,0),(3,0),(5,0),(1007,0),(3,0),(29,0),(37,0),(3,0),(11,0),(7,0),(3,0),(13,0),(5,0),(3,0),(13599191714839,0),(74484402339773,0),(3,0),(5,0),(53326131120287,0),(3,0),(31,0),(17,0),(3,0),(7,0),(13,0),(3,0),(28010498539567,0),(5,0),(3,0),(4442881348009,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_4087 : safe 20394534355 20388340224 1 4087 48 :=
  scan_sound 20394534355 20388340224 1 4087 [(61,0),(3,0),(31,0),(23,0),(3,0),(17,0),(15135452832749,0),(3,0),(11,0),(5,0),(3,0),(7,0),(20577169283273,0),(3,0),(5,0),(23,0),(3,0),(13,0),(7,0),(3,0),(75654340319065,0),(6722515827431,0),(3,0),(689,0),(5,0),(3,0),(115,0),(41,0),(3,0),(5,0),(11,0),(3,0),(7,0),(31,0),(3,0),(35712615575635,0),(65,0),(3,0),(23,0),(5,0),(3,0),(11,0),(43,0),(3,0),(5,0),(65889700123799,0),(3,0),(37,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_4183 : safe 20394534355 20388340224 1 4183 48 :=
  scan_sound 20394534355 20388340224 1 4183 [(47,0),(3,0),(53,0),(59,0),(3,0),(7,0),(5,0),(3,0),(13,0),(56146142783663,0),(3,0),(5,0),(7,0),(3,0),(13,0),(11,0),(3,0),(19,0),(9171256878629,0),(3,0),(41,0),(5,0),(3,0),(16314772601563,0),(529,0),(3,0),(5,0),(19,0),(3,0),(20706239300311,0),(74517853166717,0),(3,0),(31,0),(7,0),(3,0),(51104832203443,0),(5,0),(3,0),(17063085323917,0),(38611911077627,0),(3,0),(5,0),(17,0),(3,0),(65150511649897,0),(58285347831287,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_4279 : safe 20394534355 20388340224 1 4279 48 :=
  scan_sound 20394534355 20388340224 1 4279 [(11,0),(3,0),(1735539109477,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(82070269706255,0),(3,0),(11,0),(13,0),(3,0),(59,0),(31,0),(3,0),(19,0),(5,0),(3,0),(7,0),(29,0),(3,0),(5,0),(30845351332385,0),(3,0),(61,0),(7,0),(3,0),(23082790871095,0),(155,0),(3,0),(43,0),(5,0),(3,0),(15432864917779,0),(19,0),(3,0),(5,0),(58768183491419,0),(3,0),(7,0),(40364140256693,0),(3,0),(11,0),(17,0),(3,0),(27956608299115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_4375 : safe 20394534355 20388340224 1 4375 48 :=
  scan_sound 20394534355 20388340224 1 4375 [(5,0),(3,0),(29,0),(13,0),(3,0),(5,0),(41,0),(3,0),(50378927127649,0),(23,0),(3,0),(49732918578499,0),(53,0),(3,0),(7,0),(5,0),(3,0),(1863651150079,0),(11,0),(3,0),(5,0),(7,0),(3,0),(62682909864859,0),(40915349371265,0),(3,0),(19,0),(43,0),(3,0),(11,0),(5,0),(3,0),(23,0),(75551111211551,0),(3,0),(5,0),(30398086954649,0),(3,0),(53,0),(61,0),(3,0),(64315970813359,0),(7,0),(3,0),(31,0),(5,0),(3,0),(41,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_4471 : safe 20394534355 20388340224 1 4471 48 :=
  scan_sound 20394534355 20388340224 1 4471 [(17,0),(3,0),(5,0),(11,0),(3,0),(81202589169991,0),(19,0),(3,0),(7,0),(67,0),(3,0),(57891498714019,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(23,0),(3,0),(13,0),(6864444329063,0),(3,0),(18150274246651,0),(14094973116641,0),(3,0),(13,0),(5,0),(3,0),(7,0),(23,0),(3,0),(5,0),(13,0),(3,0),(19,0),(7,0),(3,0),(91053056340397,0),(65,0),(3,0),(29,0),(5,0),(3,0),(47,0),(22791582948887,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_4567 : safe 20394534355 20388340224 1 4567 48 :=
  scan_sound 20394534355 20388340224 1 4567 [(77431132786577,0),(3,0),(7,0),(17,0),(3,0),(23,0),(19,0),(3,0),(87947276604193,0),(5,0),(3,0),(13,0),(3352740733865,0),(3,0),(5,0),(19,0),(3,0),(43,0),(48096739147685,0),(3,0),(17,0),(11,0),(3,0),(7,0),(5,0),(3,0),(31,0),(24709294067747,0),(3,0),(5,0),(7,0),(3,0),(11,0),(41,0),(3,0),(33754977052723,0),(7441531111769,0),(3,0),(57503298127885,0),(5,0),(3,0),(155,0),(67799242445525,0),(3,0),(5,0),(63828781268855,0),(3,0),(59,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_4663 : safe 20394534355 20388340224 1 4663 48 :=
  scan_sound 20394534355 20388340224 1 4663 [(53,0),(3,0),(13,0),(7,0),(3,0),(19,0),(5,0),(3,0),(65,0),(31,0),(3,0),(5,0),(43,0),(3,0),(23,0),(13,0),(3,0),(7,0),(37,0),(3,0),(62250941560729,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(53,0),(3,0),(65080551616951,0),(27835227981917,0),(3,0),(29,0),(5921976519743,0),(3,0),(55808769441427,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(47,0),(3,0),(5889361622857,0),(7,0),(3,0),(67,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_4759 : safe 20394534355 20388340224 1 4759 48 :=
  scan_sound 20394534355 20388340224 1 4759 [(10832435777105,0),(3,0),(11,0),(5,0),(3,0),(19,0),(13,0),(3,0),(5,0),(17,0),(3,0),(7,0),(299,0),(3,0),(19,0),(13458299189771,0),(3,0),(61515074477695,0),(5,0),(3,0),(18038886799609,0),(21480641070215,0),(3,0),(5,0),(11,0),(3,0),(17,0),(57025719601379,0),(3,0),(70435246058263,0),(61,0),(3,0),(7,0),(5,0),(3,0),(11,0),(66224918508569,0),(3,0),(5,0),(7,0),(3,0),(47,0),(29,0),(3,0),(37,0),(13,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_4855 : safe 20394534355 20388340224 1 4855 48 :=
  scan_sound 20394534355 20388340224 1 4855 [(5,0),(3,0),(43,0),(13,0),(3,0),(5,0),(31,0),(3,0),(67435381332289,0),(11,0),(3,0),(88520832735523,0),(7,0),(3,0),(19,0),(5,0),(3,0),(292661799391,0),(67,0),(3,0),(5,0),(59,0),(3,0),(13,0),(47324446101089,0),(3,0),(7,0),(16932200990531,0),(3,0),(17,0),(5,0),(3,0),(7793620323313,0),(7,0),(3,0),(5,0),(13,0),(3,0),(97548133790509,0),(94497243671963,0),(3,0),(91399234062991,0),(11,0),(3,0),(97679917328905,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_4951 : safe 20394534355 20388340224 1 4951 48 :=
  scan_sound 20394534355 20388340224 1 4951 [(38921372454161,0),(3,0),(5,0),(30479480817011,0),(3,0),(11,0),(7,0),(3,0),(23,0),(5732740573103,0),(3,0),(3267745102723,0),(5,0),(3,0),(13,0),(17,0),(3,0),(5,0),(25295354272037,0),(3,0),(7,0),(60040907797319,0),(3,0),(19,0),(10606286699969,0),(3,0),(8682533494837,0),(5,0),(3,0),(5530725066199,0),(101923532345213,0),(3,0),(5,0),(29,0),(3,0),(31,0),(58047039553241,0),(3,0),(11,0),(47,0),(3,0),(7,0),(5,0),(3,0),(19977168699241,0),(71,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_5047 : safe 20394534355 20388340224 1 5047 48 :=
  scan_sound 20394534355 20388340224 1 5047 [(7,0),(3,0),(47718607636837,0),(31,0),(3,0),(13,0),(115,0),(3,0),(61,0),(5,0),(3,0),(37,0),(11,0),(3,0),(5,0),(64758767906603,0),(3,0),(23028128779423,0),(13,0),(3,0),(53,0),(7,0),(3,0),(11,0),(5,0),(3,0),(15508119772309,0),(80794042188803,0),(3,0),(5,0),(73911436188125,0),(3,0),(19,0),(16449544648127,0),(3,0),(7,0),(10405065445433,0),(3,0),(47,0),(5,0),(3,0),(23,0),(7,0),(3,0),(5,0),(11,0),(3,0),(53,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_5143 : safe 20394534355 20388340224 1 5143 48 :=
  scan_sound 20394534355 20388340224 1 5143 [(37,0),(3,0),(13,0),(19,0),(3,0),(20664694698727,0),(5,0),(3,0),(7,0),(13,0),(3,0),(5,0),(19,0),(3,0),(86766335469085,0),(7,0),(3,0),(31,0),(1370134727141,0),(3,0),(71,0),(5,0),(3,0),(16681687791259,0),(29,0),(3,0),(5,0),(23,0),(3,0),(7,0),(11,0),(3,0),(41,0),(6495682609439,0),(3,0),(13,0),(5,0),(3,0),(17,0),(23,0),(3,0),(5,0),(40074133114133,0),(3,0),(59519526568489,0),(15048124385207,0),(3,0),(62075276242891,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_5239 : safe 20394534355 20388340224 1 5239 48 :=
  scan_sound 20394534355 20388340224 1 5239 [(13,0),(3,0),(7,0),(5,0),(3,0),(29,0),(59,0),(3,0),(5,0),(7,0),(3,0),(42623623488163,0),(19,0),(3,0),(23,0),(11,0),(3,0),(74175490332511,0),(5,0),(3,0),(21077760882649,0),(19,0),(3,0),(5,0),(17,0),(3,0),(11,0),(67,0),(3,0),(11557369564663,0),(7,0),(3,0),(13,0),(5,0),(3,0),(21537101724883,0),(47,0),(3,0),(5,0),(13,0),(3,0),(17,0),(67165614162293,0),(3,0),(7,0),(73,0),(3,0),(49592879066155,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_5335 : safe 20394534355 20388340224 1 5335 48 :=
  scan_sound 20394534355 20388340224 1 5335 [(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(53541034088141,0),(3,0),(10117533879841,0),(53,0),(3,0),(11,0),(23,0),(3,0),(31,0),(5,0),(3,0),(7,0),(41,0),(3,0),(5,0),(19,0),(3,0),(299,0),(7,0),(3,0),(100486497130933,0),(17,0),(3,0),(31,0),(5,0),(3,0),(8054533022929,0),(11,0),(3,0),(5,0),(13,0),(3,0),(7,0),(41744151146363,0),(3,0),(64764631706479,0),(9438753775061,0),(3,0),(11,0),(5,0),(3,0),(61,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_5431 : safe 20394534355 20388340224 1 5431 48 :=
  scan_sound 20394534355 20388340224 1 5431 [(108152199478769,0),(3,0),(5,0),(42237720532307,0),(3,0),(18344074755847,0),(46759647014189,0),(3,0),(13,0),(18418639174799,0),(3,0),(7,0),(5,0),(3,0),(53,0),(43,0),(3,0),(5,0),(7,0),(3,0),(19,0),(13,0),(3,0),(12511757154235,0),(20593580069537,0),(3,0),(55777510606357,0),(5,0),(3,0),(11,0),(17,0),(3,0),(5,0),(23,0),(3,0),(67277662704019,0),(74361143322041,0),(3,0),(49438761458029,0),(7,0),(3,0),(37,0),(5,0),(3,0),(115,0),(107904035132375,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_5527 : safe 20394534355 20388340224 1 5527 48 :=
  scan_sound 20394534355 20388340224 1 5527 [(39476262603089,0),(3,0),(67940888959813,0),(11,0),(3,0),(7,0),(29,0),(3,0),(23,0),(5,0),(3,0),(31,0),(7,0),(3,0),(5,0),(55279392690443,0),(3,0),(67,0),(13,0),(3,0),(19,0),(7599965315975,0),(3,0),(47904413897755,0),(5,0),(3,0),(7,0),(48938316500963,0),(3,0),(5,0),(37,0),(3,0),(24133619319697,0),(7,0),(3,0),(29,0),(11,0),(3,0),(13,0),(5,0),(3,0),(71,0),(31,0),(3,0),(5,0),(41,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_5623 : safe 20394534355 20388340224 1 5623 48 :=
  scan_sound 20394534355 20388340224 1 5623 [(19,0),(3,0),(17,0),(13,0),(3,0),(43,0),(5,0),(3,0),(12031436592193,0),(403,0),(3,0),(5,0),(41847122538185,0),(3,0),(1595170316797,0),(3718989495659,0),(3,0),(23,0),(19994518193093,0),(3,0),(7,0),(5,0),(3,0),(12066835096699,0),(53,0),(3,0),(5,0),(7,0),(3,0),(13,0),(6135654549533,0),(3,0),(11,0),(12455847796223,0),(3,0),(13,0),(5,0),(3,0),(41,0),(83438889047195,0),(3,0),(5,0),(13,0),(3,0),(67381563479305,0),(29,0),(3,0),(12738980613547,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_5719 : safe 20394534355 20388340224 1 5719 48 :=
  scan_sound 20394534355 20388340224 1 5719 [(7,0),(3,0),(59,0),(5,0),(3,0),(17,0),(11,0),(3,0),(5,0),(19,0),(3,0),(4328821853827,0),(94371518985257,0),(3,0),(7,0),(115,0),(3,0),(11,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(73,0),(3,0),(29,0),(23,0),(3,0),(53,0),(1373108390525,0),(3,0),(55097222586961,0),(5,0),(3,0),(7,0),(54728271047129,0),(3,0),(5,0),(11,0),(3,0),(23702007919855,0),(7,0),(3,0),(117120016468585,0),(37,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_5815 : safe 20394534355 20388340224 1 5815 48 :=
  scan_sound 20394534355 20388340224 1 5815 [(5,0),(3,0),(11,0),(35299388466899,0),(3,0),(5,0),(31,0),(3,0),(7,0),(19,0),(3,0),(13,0),(14969066037641,0),(3,0),(854455762621,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(22759669261223,0),(3,0),(45830611238203,0),(11,0),(3,0),(51753601996693,0),(2414830310147,0),(3,0),(7,0),(5,0),(3,0),(9651243488689,0),(20379328306367,0),(3,0),(5,0),(7,0),(3,0),(43,0),(71,0),(3,0),(65597475984463,0),(17,0),(3,0),(56790823749577,0),(5,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_5911 : safe 20394534355 20388340224 1 5911 48 :=
  scan_sound 20394534355 20388340224 1 5911 [(23,0),(3,0),(5,0),(61,0),(3,0),(31,0),(85317973497101,0),(3,0),(247,0),(7,0),(3,0),(17,0),(5,0),(3,0),(11542534986013,0),(13,0),(3,0),(5,0),(19,0),(3,0),(11,0),(13,0),(3,0),(7,0),(59,0),(3,0),(67,0),(5,0),(3,0),(47,0),(7,0),(3,0),(5,0),(43,0),(3,0),(92080311671155,0),(31,0),(3,0),(63314825974093,0),(53,0),(3,0),(13,0),(5,0),(3,0),(7,0),(17,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_6007 : safe 20394534355 20388340224 1 6007 48 :=
  scan_sound 20394534355 20388340224 1 6007 [(36870843718193,0),(3,0),(87698295115045,0),(7,0),(3,0),(11,0),(13,0),(3,0),(19,0),(5,0),(3,0),(3925120784803,0),(37,0),(3,0),(5,0),(3739885965035,0),(3,0),(7,0),(7748954328389,0),(3,0),(115084680405721,0),(23,0),(3,0),(48305015354875,0),(5,0),(3,0),(73,0),(11,0),(3,0),(5,0),(13291216859549,0),(3,0),(13,0),(2801829029759,0),(3,0),(59,0),(95,0),(3,0),(7,0),(5,0),(3,0),(4043549701903,0),(82347774848117,0),(3,0),(5,0),(7,0),(3,0),(123604138900267,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_6103 : safe 20394534355 20388340224 1 6103 48 :=
  scan_sound 20394534355 20388340224 1 6103 [(17,0),(3,0),(31,0),(41,0),(3,0),(121925478106279,0),(5,0),(3,0),(29,0),(97177532977199,0),(3,0),(5,0),(11,0),(3,0),(22826462879197,0),(81153554352971,0),(3,0),(17,0),(7,0),(3,0),(107529369269305,0),(5,0),(3,0),(11,0),(119597859632705,0),(3,0),(5,0),(47,0),(3,0),(61,0),(23,0),(3,0),(7,0),(31,0),(3,0),(42930044955187,0),(5,0),(3,0),(37,0),(7,0),(3,0),(5,0),(23,0),(3,0),(41,0),(11,0),(3,0),(35531940379531,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_6199 : safe 20394534355 20388340224 1 6199 48 :=
  scan_sound 20394534355 20388340224 1 6199 [(155,0),(3,0),(49785396663781,0),(5,0),(3,0),(7,0),(73660813211693,0),(3,0),(5,0),(120919040038799,0),(3,0),(88287138791011,0),(7,0),(3,0),(13,0),(19572186421163,0),(3,0),(23,0),(5,0),(3,0),(17,0),(79,0),(3,0),(5,0),(75902753844641,0),(3,0),(7,0),(13,0),(3,0),(3716557921207,0),(11,0),(3,0),(11433052386097,0),(5,0),(3,0),(95,0),(35026832068793,0),(3,0),(5,0),(81975544468187,0),(3,0),(11,0),(61,0),(3,0),(15901551512905,0),(19,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_6295 : safe 20394534355 20388340224 1 6295 48 :=
  scan_sound 20394534355 20388340224 1 6295 [(5,0),(3,0),(22150776194629,0),(23,0),(3,0),(5,0),(7,0),(3,0),(107168567668705,0),(59,0),(3,0),(13,0),(71,0),(3,0),(31,0),(5,0),(3,0),(14682222425215,0),(13,0),(3,0),(5,0),(108288328959623,0),(3,0),(17,0),(13,0),(3,0),(11,0),(7,0),(3,0),(3582373931287,0),(5,0),(3,0),(265,0),(84049483881887,0),(3,0),(5,0),(125811828427289,0),(3,0),(23,0),(50766655301435,0),(3,0),(7,0),(11320430207381,0),(3,0),(13,0),(5,0),(3,0),(22214638068811,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_6391 : safe 20394534355 20388340224 1 6391 48 :=
  scan_sound 20394534355 20388340224 1 6391 [(7,0),(3,0),(5,0),(24692796346643,0),(3,0),(37,0),(19,0),(3,0),(43,0),(13,0),(3,0),(11,0),(5,0),(3,0),(7,0),(247,0),(3,0),(5,0),(67339494907589,0),(3,0),(59,0),(7,0),(3,0),(41,0),(47,0),(3,0),(17,0),(5,0),(3,0),(5704962106999,0),(82968789320477,0),(3,0),(5,0),(11,0),(3,0),(7,0),(23,0),(3,0),(29,0),(19979453052827,0),(3,0),(13,0),(5,0),(3,0),(11,0),(43870273745303,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_6487 : safe 20394534355 20388340224 1 6487 48 :=
  scan_sound 20394534355 20388340224 1 6487 [(13,0),(3,0),(108320121648901,0),(43,0),(3,0),(73,0),(67,0),(3,0),(7,0),(5,0),(3,0),(23,0),(17,0),(3,0),(5,0),(7,0),(3,0),(48802359449407,0),(11,0),(3,0),(61,0),(9663556515143,0),(3,0),(47,0),(5,0),(3,0),(13,0),(31,0),(3,0),(5,0),(75549312404861,0),(3,0),(13,0),(94486564414559,0),(3,0),(79,0),(7,0),(3,0),(109302971531149,0),(5,0),(3,0),(1059841480687,0),(1643,0),(3,0),(5,0),(299,0),(3,0),(113107170768139,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_6583 : safe 20394534355 20388340224 1 6583 1 :=
  scan_sound 20394534355 20388340224 1 6583 [(29,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 20394534355 20388340224 1 := block (n:=3265) (join (join (join (join (join (join z_1_2_2_1_11_55 z_1_2_2_1_11_151) (join z_1_2_2_1_11_247 z_1_2_2_1_11_343)) (join (join z_1_2_2_1_11_439 z_1_2_2_1_11_535) (join z_1_2_2_1_11_631 z_1_2_2_1_11_727))) (join (join (join z_1_2_2_1_11_823 z_1_2_2_1_11_919) (join z_1_2_2_1_11_1015 z_1_2_2_1_11_1111)) (join (join z_1_2_2_1_11_1207 z_1_2_2_1_11_1303) (join z_1_2_2_1_11_1399 (join z_1_2_2_1_11_1495 z_1_2_2_1_11_1591))))) (join (join (join (join z_1_2_2_1_11_1687 z_1_2_2_1_11_1783) (join z_1_2_2_1_11_1879 z_1_2_2_1_11_1975)) (join (join z_1_2_2_1_11_2071 z_1_2_2_1_11_2167) (join z_1_2_2_1_11_2263 z_1_2_2_1_11_2359))) (join (join (join z_1_2_2_1_11_2455 z_1_2_2_1_11_2551) (join z_1_2_2_1_11_2647 z_1_2_2_1_11_2743)) (join (join z_1_2_2_1_11_2839 z_1_2_2_1_11_2935) (join z_1_2_2_1_11_3031 (join z_1_2_2_1_11_3127 z_1_2_2_1_11_3223)))))) (join (join (join (join (join z_1_2_2_1_11_3319 z_1_2_2_1_11_3415) (join z_1_2_2_1_11_3511 z_1_2_2_1_11_3607)) (join (join z_1_2_2_1_11_3703 z_1_2_2_1_11_3799) (join z_1_2_2_1_11_3895 z_1_2_2_1_11_3991))) (join (join (join z_1_2_2_1_11_4087 z_1_2_2_1_11_4183) (join z_1_2_2_1_11_4279 z_1_2_2_1_11_4375)) (join (join z_1_2_2_1_11_4471 z_1_2_2_1_11_4567) (join z_1_2_2_1_11_4663 (join z_1_2_2_1_11_4759 z_1_2_2_1_11_4855))))) (join (join (join (join z_1_2_2_1_11_4951 z_1_2_2_1_11_5047) (join z_1_2_2_1_11_5143 z_1_2_2_1_11_5239)) (join (join z_1_2_2_1_11_5335 z_1_2_2_1_11_5431) (join z_1_2_2_1_11_5527 (join z_1_2_2_1_11_5623 z_1_2_2_1_11_5719)))) (join (join (join z_1_2_2_1_11_5815 z_1_2_2_1_11_5911) (join z_1_2_2_1_11_6007 z_1_2_2_1_11_6103)) (join (join z_1_2_2_1_11_6199 z_1_2_2_1_11_6295) (join z_1_2_2_1_11_6391 (join z_1_2_2_1_11_6487 z_1_2_2_1_11_6583))))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_55 : safe 20394534355 20388340224 2 55 48 :=
  scan_sound 20394534355 20388340224 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_151 : safe 20394534355 20388340224 2 151 48 :=
  scan_sound 20394534355 20388340224 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_247 : safe 20394534355 20388340224 2 247 48 :=
  scan_sound 20394534355 20388340224 2 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_343 : safe 20394534355 20388340224 2 343 48 :=
  scan_sound 20394534355 20388340224 2 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_439 : safe 20394534355 20388340224 2 439 48 :=
  scan_sound 20394534355 20388340224 2 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_535 : safe 20394534355 20388340224 2 535 48 :=
  scan_sound 20394534355 20388340224 2 535 [(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_631 : safe 20394534355 20388340224 2 631 48 :=
  scan_sound 20394534355 20388340224 2 631 [(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_727 : safe 20394534355 20388340224 2 727 48 :=
  scan_sound 20394534355 20388340224 2 727 [(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_823 : safe 20394534355 20388340224 2 823 48 :=
  scan_sound 20394534355 20388340224 2 823 [(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_919 : safe 20394534355 20388340224 2 919 48 :=
  scan_sound 20394534355 20388340224 2 919 [(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1015 : safe 20394534355 20388340224 2 1015 48 :=
  scan_sound 20394534355 20388340224 2 1015 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1111 : safe 20394534355 20388340224 2 1111 48 :=
  scan_sound 20394534355 20388340224 2 1111 [(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1207 : safe 20394534355 20388340224 2 1207 48 :=
  scan_sound 20394534355 20388340224 2 1207 [(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1303 : safe 20394534355 20388340224 2 1303 48 :=
  scan_sound 20394534355 20388340224 2 1303 [(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1399 : safe 20394534355 20388340224 2 1399 48 :=
  scan_sound 20394534355 20388340224 2 1399 [(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(31,0),(0,0),(3,0),(7,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1495 : safe 20394534355 20388340224 2 1495 48 :=
  scan_sound 20394534355 20388340224 2 1495 [(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17,0),(3,0),(37,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(29,0),(3,0),(23,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1591 : safe 20394534355 20388340224 2 1591 48 :=
  scan_sound 20394534355 20388340224 2 1591 [(37,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(23,0),(3,0),(0,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1687 : safe 20394534355 20388340224 2 1687 48 :=
  scan_sound 20394534355 20388340224 2 1687 [(7,0),(3,0),(19,0),(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(5,0),(3,0),(37,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(0,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1783 : safe 20394534355 20388340224 2 1783 48 :=
  scan_sound 20394534355 20388340224 2 1783 [(0,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(7,0),(3,0),(23,0),(17,0),(3,0),(0,0),(5,0),(3,0),(31,0),(0,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(0,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1879 : safe 20394534355 20388340224 2 1879 48 :=
  scan_sound 20394534355 20388340224 2 1879 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(31,0),(3,0),(5,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(0,0),(0,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_1975 : safe 20394534355 20388340224 2 1975 48 :=
  scan_sound 20394534355 20388340224 2 1975 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(43,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(0,0),(3,0),(11,0),(29,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_2071 : safe 20394534355 20388340224 2 2071 48 :=
  scan_sound 20394534355 20388340224 2 2071 [(19,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_2167 : safe 20394534355 20388340224 2 2167 48 :=
  scan_sound 20394534355 20388340224 2 2167 [(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(0,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(0,0),(3,0),(0,0),(47,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(37,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_2263 : safe 20394534355 20388340224 2 2263 48 :=
  scan_sound 20394534355 20388340224 2 2263 [(31,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(43,0),(0,0),(3,0),(5,0),(0,0),(3,0),(29,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_2359 : safe 20394534355 20388340224 2 2359 48 :=
  scan_sound 20394534355 20388340224 2 2359 [(7,0),(3,0),(17,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(29,0),(3,0),(0,0),(19,0),(3,0),(0,0),(41,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(31,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_2455 : safe 20394534355 20388340224 2 2455 42 :=
  scan_sound 20394534355 20388340224 2 2455 [(5,0),(3,0),(0,0),(23,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(0,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(17,0),(3,0),(43,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 20394534355 20388340224 2 := block (n:=1242) (join (join (join (join z_1_2_2_1_12_55 (join z_1_2_2_1_12_151 z_1_2_2_1_12_247)) (join z_1_2_2_1_12_343 (join z_1_2_2_1_12_439 z_1_2_2_1_12_535))) (join (join z_1_2_2_1_12_631 (join z_1_2_2_1_12_727 z_1_2_2_1_12_823)) (join (join z_1_2_2_1_12_919 z_1_2_2_1_12_1015) (join z_1_2_2_1_12_1111 z_1_2_2_1_12_1207)))) (join (join (join z_1_2_2_1_12_1303 (join z_1_2_2_1_12_1399 z_1_2_2_1_12_1495)) (join z_1_2_2_1_12_1591 (join z_1_2_2_1_12_1687 z_1_2_2_1_12_1783))) (join (join z_1_2_2_1_12_1879 (join z_1_2_2_1_12_1975 z_1_2_2_1_12_2071)) (join (join z_1_2_2_1_12_2167 z_1_2_2_1_12_2263) (join z_1_2_2_1_12_2359 z_1_2_2_1_12_2455))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_55 : safe 20394534355 20388340224 3 55 48 :=
  scan_sound 20394534355 20388340224 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_151 : safe 20394534355 20388340224 3 151 48 :=
  scan_sound 20394534355 20388340224 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_247 : safe 20394534355 20388340224 3 247 48 :=
  scan_sound 20394534355 20388340224 3 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_343 : safe 20394534355 20388340224 3 343 8 :=
  scan_sound 20394534355 20388340224 3 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 20394534355 20388340224 3 := block (n:=152) (join (join z_1_2_2_1_13_55 z_1_2_2_1_13_151) (join z_1_2_2_1_13_247 z_1_2_2_1_13_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_55 : safe 20394534355 20388340224 4 55 28 :=
  scan_sound 20394534355 20388340224 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 20394534355 20388340224 4 := block (n:=28) z_1_2_2_1_14_55 (by decide)
private lemma b_1_2_2_1_15 : barrier 20394534355 20388340224 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 20394534355 20388340224 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 20394534355 20388340224 [] := by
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

private lemma row_1_2_2_1 : certified 384802535 377561856 [53] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5 : certified 355373221925735 349049517320448 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 53] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 53] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [53] := branch (takeCase (fun _ => quick 1527507997271 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 53] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 53] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [53] := branch (takeCase (fun _ => quick 3117128509507559 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 53] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [31, 53] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 53] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_55 : safe 16847658815 16814407680 1 55 48 :=
  scan_sound 16847658815 16814407680 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_151 : safe 16847658815 16814407680 1 151 48 :=
  scan_sound 16847658815 16814407680 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_247 : safe 16847658815 16814407680 1 247 48 :=
  scan_sound 16847658815 16814407680 1 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_343 : safe 16847658815 16814407680 1 343 48 :=
  scan_sound 16847658815 16814407680 1 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_439 : safe 16847658815 16814407680 1 439 48 :=
  scan_sound 16847658815 16814407680 1 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(373074501143,0),(7,0),(3,0),(5,0),(11,0),(3,0),(297753266339,0),(549120094993,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_535 : safe 16847658815 16814407680 1 535 48 :=
  scan_sound 16847658815 16814407680 1 535 [(5,0),(3,0),(7,0),(734201693623,0),(3,0),(5,0),(1641257829769,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(1491159724121,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(649729220347,0),(3,0),(7,0),(11,0),(3,0),(531392106065,0),(19,0),(3,0),(616524039755,0),(5,0),(3,0),(1435023622973,0),(133362138163,0),(3,0),(5,0),(95,0),(3,0),(13,0),(1031191792543,0),(3,0),(1702195353731,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_631 : safe 16847658815 16814407680 1 631 48 :=
  scan_sound 16847658815 16814407680 1 631 [(566711723485,0),(3,0),(5,0),(7,0),(3,0),(1664652165179,0),(115,0),(3,0),(692493291053,0),(11,0),(3,0),(1792266092903,0),(5,0),(3,0),(1148216957753,0),(431231908111,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1420624663771,0),(3,0),(1621643661023,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(813242666713,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(262048244863,0),(3,0),(23,0),(5,0),(3,0),(1629374188373,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_727 : safe 16847658815 16814407680 1 727 48 :=
  scan_sound 16847658815 16814407680 1 727 [(65,0),(3,0),(17,0),(62201465719,0),(3,0),(11,0),(386198588233,0),(3,0),(155,0),(5,0),(3,0),(7,0),(2258566401013,0),(3,0),(5,0),(1774179528175,0),(3,0),(397535544659,0),(7,0),(3,0),(13,0),(1773834379963,0),(3,0),(1459559839679,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(423885101497,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(468300660803,0),(1518612277681,0),(3,0),(5,0),(19,0),(3,0),(1530090285359,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_823 : safe 16847658815 16814407680 1 823 48 :=
  scan_sound 16847658815 16814407680 1 823 [(1287913831837,0),(3,0),(115,0),(104893989463,0),(3,0),(7,0),(5,0),(3,0),(1658946412013,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(2147394689743,0),(3,0),(65,0),(1459889585953,0),(3,0),(913082419493,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(1835136029383,0),(3,0),(2467224869867,0),(65,0),(3,0),(1376089299677,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(361277732497,0),(3,0),(95,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_919 : safe 16847658815 16814407680 1 919 47 :=
  scan_sound 16847658815 16814407680 1 919 [(115,0),(3,0),(13,0),(5,0),(3,0),(155,0),(7,0),(3,0),(5,0),(3049390340803,0),(3,0),(945702035975,0),(23,0),(3,0),(887061810137,0),(13,0),(3,0),(265,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(2549835958381,0),(3,0),(1893243146705,0),(7,0),(3,0),(145646566859,0),(11,0),(3,0),(1837043036861,0),(5,0),(3,0),(23,0),(155,0),(3,0),(5,0),(410541113119,0),(3,0),(7,0),(17,0),(3,0),(19,0),(3084878614123,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 16847658815 16814407680 1 := block (n:=479) (join (join (join z_1_3_1_1_11_55 z_1_3_1_1_11_151) (join z_1_3_1_1_11_247 (join z_1_3_1_1_11_343 z_1_3_1_1_11_439))) (join (join z_1_3_1_1_11_535 z_1_3_1_1_11_631) (join z_1_3_1_1_11_727 (join z_1_3_1_1_11_823 z_1_3_1_1_11_919)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_55 : safe 16847658815 16814407680 2 55 48 :=
  scan_sound 16847658815 16814407680 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_151 : safe 16847658815 16814407680 2 151 48 :=
  scan_sound 16847658815 16814407680 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_247 : safe 16847658815 16814407680 2 247 48 :=
  scan_sound 16847658815 16814407680 2 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_343 : safe 16847658815 16814407680 2 343 48 :=
  scan_sound 16847658815 16814407680 2 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_439 : safe 16847658815 16814407680 2 439 48 :=
  scan_sound 16847658815 16814407680 2 439 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(245084586042019,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_535 : safe 16847658815 16814407680 2 535 48 :=
  scan_sound 16847658815 16814407680 2 535 [(5,0),(3,0),(7,0),(169560541929187,0),(3,0),(5,0),(309198538548835,0),(3,0),(19,0),(7,0),(3,0),(13015570259971,0),(13,0),(3,0),(155,0),(5,0),(3,0),(98632443446827,0),(631447688795251,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(78074204647507,0),(19,0),(3,0),(1144538789731291,0),(5,0),(3,0),(574398433276555,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(1029683773141939,0),(3,0),(457922456915467,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_631 : safe 16847658815 16814407680 2 631 48 :=
  scan_sound 16847658815 16814407680 2 631 [(266792647899979,0),(3,0),(5,0),(7,0),(3,0),(257602779933883,0),(175612323314083,0),(3,0),(296850347209387,0),(11,0),(3,0),(23465,0),(5,0),(3,0),(65,0),(152722854635539,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1370431237218811,0),(3,0),(815693011019827,0),(7,0),(3,0),(1550488710365587,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(1068119454172195,0),(19,0),(3,0),(7,0),(918922381880947,0),(3,0),(23,0),(5,0),(3,0),(363872484141211,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_727 : safe 16847658815 16814407680 2 727 48 :=
  scan_sound 16847658815 16814407680 2 727 [(390071010231691,0),(3,0),(17,0),(95,0),(3,0),(11,0),(906728232522979,0),(3,0),(1483658362472683,0),(5,0),(3,0),(7,0),(535740525924187,0),(3,0),(5,0),(65,0),(3,0),(1005045646823851,0),(7,0),(3,0),(13,0),(155,0),(3,0),(1475496158302963,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(693299144031619,0),(3,0),(7,0),(13,0),(3,0),(1976569904341219,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(155,0),(3,0),(5,0),(19,0),(3,0),(1097345740686163,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_823 : safe 16847658815 16814407680 2 823 48 :=
  scan_sound 16847658815 16814407680 2 823 [(822603703424971,0),(3,0),(752543922455155,0),(50514728658211,0),(3,0),(7,0),(5,0),(3,0),(248294387328811,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(469846277287315,0),(3,0),(1485433245066091,0),(1359333271665715,0),(3,0),(306518692996603,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(839291234900611,0),(3,0),(95,0),(258081608418499,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(1084788479836627,0),(3,0),(1402280151288091,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_919 : safe 16847658815 16814407680 2 919 47 :=
  scan_sound 16847658815 16814407680 2 919 [(1235,0),(3,0),(13,0),(5,0),(3,0),(1022912587508731,0),(7,0),(3,0),(5,0),(494414115786379,0),(3,0),(1737465760486147,0),(23,0),(3,0),(1025301688753219,0),(13,0),(3,0),(734296579767595,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(704381808634411,0),(3,0),(65,0),(7,0),(3,0),(726279616060123,0),(11,0),(3,0),(2654892027685771,0),(5,0),(3,0),(23,0),(65,0),(3,0),(5,0),(2015,0),(3,0),(7,0),(17,0),(3,0),(19,0),(751036910593051,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 16847658815 16814407680 2 := block (n:=479) (join (join (join z_1_3_1_1_12_55 z_1_3_1_1_12_151) (join z_1_3_1_1_12_247 (join z_1_3_1_1_12_343 z_1_3_1_1_12_439))) (join (join z_1_3_1_1_12_535 z_1_3_1_1_12_631) (join z_1_3_1_1_12_727 (join z_1_3_1_1_12_823 z_1_3_1_1_12_919)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_55 : safe 16847658815 16814407680 3 55 48 :=
  scan_sound 16847658815 16814407680 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_151 : safe 16847658815 16814407680 3 151 48 :=
  scan_sound 16847658815 16814407680 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_247 : safe 16847658815 16814407680 3 247 48 :=
  scan_sound 16847658815 16814407680 3 247 [(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_343 : safe 16847658815 16814407680 3 343 17 :=
  scan_sound 16847658815 16814407680 3 343 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 16847658815 16814407680 3 := block (n:=161) (join (join z_1_3_1_1_13_55 z_1_3_1_1_13_151) (join z_1_3_1_1_13_247 z_1_3_1_1_13_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_55 : safe 16847658815 16814407680 4 55 30 :=
  scan_sound 16847658815 16814407680 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 16847658815 16814407680 4 := block (n:=30) z_1_3_1_1_14_55 (by decide)
private lemma b_1_3_1_1_15 : barrier 16847658815 16814407680 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 16847658815 16814407680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 16847658815 16814407680 [] := by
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

private lemma row_1_3_1_1 : certified 317880355 311377920 [53] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 65411228207 (by decide)) (takeCase (fun _ => quick 5371437559123 (by decide)) (takeCase (fun _ => quick 209704833071207 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [53] := branch (takeCase (fun _ => quick 6177930469 (by decide)) (takeCase (fun _ => quick 3827903694833 (by decide)) (takeCase (fun _ => quick 154188093725773 (by decide)) (takeCase (fun _ => quick 13320265507441337 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [53] := branch (takeCase (fun _ => quick 45245505876517 (by decide)) (takeCase (fun _ => quick 3755765199239729 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [53] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 53] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [53] := branch (takeCase (fun _ => quick 63809752061 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 53] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 53] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [53] := branch (takeCase (fun _ => quick 9227680554797 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 53] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 53] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_6_1 : certified 2045986997741765 2007930805565440 [53] := branch (takeCase (fun _ => quick 13083071017611101 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 53] := branch (takeCase row_1_3_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [31, 53] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 53] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [53] := branch (takeCase (fun _ => quick 8853873337 (by decide)) (takeCase (fun _ => quick 6518617442549 (by decide)) (takeCase (fun _ => quick 27841392838081 (by decide)) (takeCase (fun _ => quick 40885441891842269 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [53] := branch (takeCase (fun _ => quick 9741407221159 (by decide)) (takeCase (fun _ => quick 103990583031275 (by decide)) (takeCase (fun _ => quick 4261123074809887 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [53] := branch (takeCase (fun _ => quick 653201782657255 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 53] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [53] := branch (takeCase (fun _ => quick 2679469589423 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 53] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 53] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [53] := branch (takeCase (fun _ => quick 1149466068826559 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 53] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_5_1 : certified 1690163172047545 1658737495554048 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 53] := branch (takeCase row_1_4_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [31, 53] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 53] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [53] := branch (takeCase (fun _ => quick 588937503619 (by decide)) (takeCase (fun _ => quick 35075711368151 (by decide)) (takeCase (fun _ => quick 63694435951963 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [53] := branch (takeCase (fun _ => quick 29201730962461 (by decide)) (takeCase (fun _ => quick 1682796513468233 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 53] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [53] := branch (takeCase (fun _ => quick 10159946354549 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 53] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_2 : certified 1881864098933845 1848729955161600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 53] := branch (takeCase row_1_5_3_1 (takeCase row_1_5_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_4_1 : certified 1396221750821885 1370261730001920 [53] := branch (takeCase (fun _ => quick 4242312569455397 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 53] := branch (takeCase row_1_5_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 53] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 53] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [53] := branch (takeCase (fun _ => quick 14726674857169 (by decide)) (takeCase (fun _ => quick 474980197889453 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [53] := branch (takeCase (fun _ => quick 1824261283916431 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 53] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [53] := branch (takeCase (fun _ => quick 169875860447063 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_2 : certified 1554583386075785 1527091669028184 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 53] := branch (takeCase row_1_6_2_1 (takeCase row_1_6_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_3_1 : certified 1153400576765905 1131951495843840 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 53] := branch (takeCase row_1_6_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 53] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 53] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [53] := branch (takeCase (fun _ => quick 62561145107467 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_2 : certified 1284221058062605 1259229298037760 [53] := branch (takeCase (fun _ => quick 7660478638765717 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 53] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2_1 : certified 952809172110965 935016853729280 [53] := branch (takeCase (fun _ => quick 3133243809984557 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 53] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 53] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 53] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 787103229135145 771008472557568 [53] := branch (takeCase (fun _ => quick 35880209696738089 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 53] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 53] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 53] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 53] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 53] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 53] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 53] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 53] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

private lemma row_2_1_1_1 : certified 11447215 11243520 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2 : certified 354863665 348900480 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6 : certified 327724046764465 322227736456320 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 53] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_2_1_2_1 : certified 263285945 259069440 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 53] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 53] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 53] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 53] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 53] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_7_1 : certified 1694598649099135 1667596835635200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 53] := branch (takeCase row_2_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [31, 53] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 53] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

private lemma row_2_2_1_1 : certified 217497085 214189056 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 53] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 53] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 53] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 53] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_2 : certified 1886802654668035 1863501031907424 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 53] := branch (takeCase row_2_2_5_1 (takeCase row_2_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_6_1 : certified 1399885840560155 1381205204779392 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 53] := branch (takeCase row_2_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 53] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 53] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 53] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 53] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 53] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_2 : certified 1558663062551855 1539626322716640 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 53] := branch (takeCase row_2_3_4_1 (takeCase row_2_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_5_1 : certified 1156427433506215 1141153214423040 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 53] := branch (takeCase row_2_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 53] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 53] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 53] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_3 : certified 1735449043181555 1714180644443904 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 53] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase row_2_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_2 : certified 1287591225586315 1271870121625920 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 53] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4_1 : certified 955309618983395 942698498680704 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 53] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 53] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 53] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_3 : certified 1433631818280415 1413502121041920 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 53] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase row_2_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_2 : certified 1063662316788695 1050593119566480 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 53] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 789168815681935 778748569804800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 53] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 53] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 53] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2 : certified 878677566042835 866311884573984 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 53] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 651922065128555 643263473876352 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 53] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 53] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 53] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 538544314671415 530430640865280 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 53] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 53] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 53] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 53] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 53] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 53] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 53] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 53] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

private lemma row_3_1_1_1 : certified 148813795 146227200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 53] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 53] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 53] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_3 : certified 1740003363458165 1714780065689600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 53] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase row_3_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_2 : certified 1290970237404445 1272215038348800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 53] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6_1 : certified 957816627751685 942950930790400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 53] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 53] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 53] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 53] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_4 : certified 1937357242111265 1914142449634800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 53] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase row_3_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_3 : certified 1437394082856745 1420280373657600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 53] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase row_3_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_2 : certified 1066453674377585 1053725777339760 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 53] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 791239822925305 781009352847360 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 53] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 53] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 53] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_4 : certified 1600425547831045 1578606750336000 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 53] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase row_3_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_3 : certified 1187412503229485 1173344916889600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 53] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase row_3_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_2 : certified 880983470138005 870586391808000 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 53] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 653632897199165 645270669209600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 53] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 53] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 53] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_3 : certified 980905980928705 967539189227520 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 53] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 727768953592265 719128751192880 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 53] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 539957610729745 533051736268800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 53] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 53] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 53] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 601200439924045 592988853542400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 53] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 446051939298485 440312636467200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 53] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 53] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 53] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 368477688985705 363078781685760 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 53] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 53] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 53] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 53] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 53] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 53] := branch (capEnd (by decide))

private lemma row_3_8_2 : certified 98692588762848665 94378263678563760 [31, 53] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 53] := branch (takeCase row_3_8_1 (takeCase row_3_8_2 (capEnd (by decide))))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [31, 53] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 53] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 53] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_5 : certified 1786624642038535 1757456087224320 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 53] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase row_4_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_4 : certified 1325560218286655 1306281160461200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 53] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase row_4_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_3 : certified 983480161954615 969251528294400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 53] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2 : certified 729678829837295 719101199335440 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 53] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 541374615685735 532989487779840 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 53] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 53] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 53] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_4 : certified 1095028006410715 1079985075158880 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 53] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_3 : certified 812440133788595 802730000986368 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 53] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 602778163778635 595601348840640 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 53] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 447222508609955 441454271011968 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 53] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 53] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 53] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3 : certified 671146197477535 662017081589760 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 53] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 497947178773655 492047787265440 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 53] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 369444681025615 364728745574400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 53] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 53] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 53] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 411347669421715 405742173762528 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 53] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 53] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 53] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 53] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 53] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 53] := branch (capEnd (by decide))

private lemma row_4_5_4 : certified 98951586663086495 94636759348190640 [31, 53] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 53] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (takeCase row_4_5_4 (capEnd (by decide))))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [31, 53] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 53] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [31, 53] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 53] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [31, 53] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 53] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 53] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_4 : certified 749229688596805 736999521350400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 53] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 555880091539565 547796113213440 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 53] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 412427164690645 406448125171200 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 53] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 53] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 53] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 53] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 459205293010945 452897618374656 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 53] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 340700701266185 336618611779464 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 53] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 53] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 53] := branch (capEnd (by decide))

private lemma row_5_2_6 : certified 99211264248730985 94871532503284488 [31, 53] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 53] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (takeCase row_5_2_6 (capEnd (by decide))))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 53] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 53] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 53] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [31, 53] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 53] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 53] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [31, 53] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 53] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [31, 53] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 53] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [31, 53] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 53] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [31, 53] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 53] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 53] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 314193095218015 309064050647040 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 53] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 53] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 53] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [31, 53] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 53] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 53] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 53] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [31, 53] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 53] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 53] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [31, 53] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 53] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [31, 53] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 53] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [31, 53] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 53] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 53] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 53] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 53] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 53] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 53] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [31, 53] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 53] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 53] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_2_2_1 : certified 1857368339160815 1833266694282240 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 53] := branch (takeCase row_7_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [31, 53] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 53] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1_1 : certified 1534347758437195 1511907945676800 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 53] := branch (takeCase row_7_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 53] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 53] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 53] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 53] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 53] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 53] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 53] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_2 : certified 1712859131994985 1684842860223360 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 53] := branch (takeCase row_8_1_1_1 (takeCase row_8_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_8_1_2_1 : certified 1270830968899505 1251048139246080 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 53] := branch (takeCase row_8_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 53] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 53] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1049816887351765 1034320450747392 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 53] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 53] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 53] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 53] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 53] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 53] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 53] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 53] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 718295765030155 705835478261760 [53] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 53] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 53] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 53] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 53] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 53] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 53] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 53] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 53] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 53] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 53] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 53] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 53] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3_1 : certified 108740710493113465 103801930022565120 [31, 53] := branch (capEnd (by decide))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 53] := branch (takeCase row_10_3_1 (capEnd (by decide)))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 53] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 53] := branch (capEnd (by decide))

private lemma row_11_1_2 : certified 90065020602329435 85892273818209600 [31, 53] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 53] := branch (takeCase row_11_1_1 (takeCase row_11_1_2 (capEnd (by decide))))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [31, 53] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 53] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 53] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [31, 53] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 53] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 53] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 31, 53] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 53] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 53] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 53] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 53, 57, 65, 69, 93, 95, 115, 155, 159, 195, 247, 265, 285, 299, 345, 403, 437, 465, 589, 689, 713, 741, 795, 897, 1007, 1209, 1219, 1235, 1311, 1495, 1643, 1767, 2015, 2067, 2139, 2185, 2945, 3021, 3445, 3565, 3657, 3705, 4485, 4929, 5035, 5681, 6045, 6095, 6555, 7657, 8215, 8835, 9269, 10335, 10695, 13091, 13547, 15105, 15847, 17043, 18285, 21359, 22971, 23161, 24645, 27807, 28405, 31217, 37789, 38285, 39273, 40641, 46345, 47541, 64077, 65455, 67735, 69483, 79235, 85215, 93651, 106795, 113367, 114855, 115805, 139035, 156085, 176111, 188945, 196365, 203205, 237705, 301093, 320385, 347415, 405821, 468255, 491257, 528333, 566835, 717991, 880555, 903279, 1217463, 1473771, 1505465, 2029105, 2153973, 2456285, 2641665, 3589955, 4516395, 6087315, 7368855, 9333883, 10769865, 28001649, 46669415]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 140008245 31 31 138683595 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 55 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*53^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*53^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 53 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 140008245 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 53))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 55^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 55^8 ≤ m := by
      rw [show 55^8=55^7*55 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 140008245*55^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 55 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 55) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*53^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (53^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 53)]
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
  have lim : 3*N*55^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 140008245 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*53^(h-1)*m
  have en : 3*N*m = 140008245*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (28001649*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 140008245*M = 28001649*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (28001649*M) := (show Odd 28001649 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 53 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false)] 55 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*53^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := caseK
