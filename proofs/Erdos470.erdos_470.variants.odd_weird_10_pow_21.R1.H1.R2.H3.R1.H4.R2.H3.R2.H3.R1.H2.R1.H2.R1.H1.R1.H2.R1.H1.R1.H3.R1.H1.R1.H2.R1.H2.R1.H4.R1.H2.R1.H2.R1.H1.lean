import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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

private def limit (N D : ℕ) := max 49 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*49*(3000000*49) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*49+1) ≤ N*u*(3000000*49) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*49+1) ≤ N*u^2*(3000000*49))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 49 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*49^3*(3000000*49)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*49 ≤ q := by omega
  have pp : 49 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*49 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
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
  have upper : D*geomSum p a*(3000000*49+1) ≤ N*p^a*(3000000*49) := by
    have t : D*(u+1)*(3000000*49+1) ≤ N*u*(3000000*49) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*49+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*49 ≤ q-3000000*49 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    49 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 49 n)
    (cap : 10^21 ≤ 3*(N*(49+2*n)^a)*(49+2*n) ∨
      D*(49+2*n)^2 ≤ N*(48+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 49+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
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

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*49^2≤N*48^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*49^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*49^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*49^2) :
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
private lemma z_1_1_1_1_11_49 : safe 54736435 54190080 1 49 48 :=
  scan_sound 54736435 54190080 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(976830811,55),(65,0),(3,0),(917801077,49),(869540387,47),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(992756633,35),(3,0),(523296973,32),(7,0),(3,0),(115,0),(1502128277,29),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_145 : safe 54736435 54190080 1 145 28 :=
  scan_sound 54736435 54190080 1 145 [(5,0),(3,0),(1555519627,26),(95,0),(3,0),(5,0),(378097235,22),(3,0),(7,0),(205,0),(3,0),(1548287425,20),(13,0),(3,0),(1741921891,19),(5,0),(3,0),(350275837,17),(65,0),(3,0),(5,0),(11,0),(3,0),(1419106777,16),(917195687,15),(3,0),(1143170491,14),(1251825377,14)] (by decide)
private lemma b_1_1_1_1_11 : barrier 54736435 54190080 1 := block (n:=76) (join z_1_1_1_1_11_49 z_1_1_1_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_49 : safe 54736435 54190080 2 49 48 :=
  scan_sound 54736435 54190080 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(25473965759,0),(90279881687,0),(3,0),(65,0),(49736970959,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127260291047,0),(3,0),(154246584431,0),(7,0),(3,0),(24827297975,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_145 : safe 54736435 54190080 2 145 28 :=
  scan_sound 54736435 54190080 2 145 [(5,0),(3,0),(182579219615,0),(142486061687,0),(3,0),(5,0),(182893445039,0),(3,0),(7,0),(95,0),(3,0),(163293262679,0),(13,0),(3,0),(124626767183,0),(5,0),(3,0),(57342085007,0),(200022247391,0),(3,0),(5,0),(11,0),(3,0),(65,0),(400639819367,0),(3,0),(95,0),(157189927703,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 54736435 54190080 2 := block (n:=76) (join z_1_1_1_1_12_49 z_1_1_1_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_49 : safe 54736435 54190080 3 49 48 :=
  scan_sound 54736435 54190080 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(7514397115987,0),(65,0),(3,0),(11343925212061,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5407380774041,0),(3,0),(19566374210725,0),(7,0),(3,0),(115,0),(14773338448637,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_145 : safe 54736435 54190080 3 145 28 :=
  scan_sound 54736435 54190080 3 145 [(5,0),(3,0),(36026407798627,0),(1235,0),(3,0),(5,0),(27147369198011,0),(3,0),(7,0),(205,0),(3,0),(16222728150481,0),(13,0),(3,0),(205,0),(5,0),(3,0),(22563543012277,0),(65,0),(3,0),(5,0),(11,0),(3,0),(27897958158169,0),(59080396448039,0),(3,0),(10168660847731,0),(13480607427377,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 54736435 54190080 3 := block (n:=76) (join z_1_1_1_1_13_49 z_1_1_1_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_49 : safe 54736435 54190080 4 49 48 :=
  scan_sound 54736435 54190080 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(59889814393943,0),(644785638270407,0),(3,0),(953584625843735,0),(425887535382647,0),(3,0),(1320081135426215,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(789505624987367,0),(3,0),(30951989945783,0),(7,0),(3,0),(1986214817974151,0),(205,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_145 : safe 54736435 54190080 4 145 28 :=
  scan_sound 54736435 54190080 4 145 [(5,0),(3,0),(576510210494999,0),(3126496486187783,0),(3,0),(5,0),(385956631343159,0),(3,0),(7,0),(5929945218621239,0),(3,0),(4488259824526535,0),(13,0),(3,0),(682501541743991,0),(5,0),(3,0),(3618468384267767,0),(7358483834801303,0),(3,0),(5,0),(11,0),(3,0),(6813564593683943,0),(3134097566684135,0),(3,0),(9744996726922199,0),(1425660840250439,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 54736435 54190080 4 := block (n:=76) (join z_1_1_1_1_14_49 z_1_1_1_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_49 : safe 54736435 54190080 5 49 44 :=
  scan_sound 54736435 54190080 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(53155344852794867,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0),(221055187752556477,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 54736435 54190080 5 := block (n:=44) z_1_1_1_1_15_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_49 : safe 54736435 54190080 6 49 10 :=
  scan_sound 54736435 54190080 6 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 54736435 54190080 6 := block (n:=10) z_1_1_1_1_16_49 (by decide)
private lemma row_1_1_1_1_1 : certified 54736435 54190080 [] := by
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
private lemma z_1_1_1_1_21_49 : safe 2572612445 2548062720 1 49 48 :=
  scan_sound 2572612445 2548062720 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(52197829787,0),(29780240461,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(59370405559,0),(3,0),(51737871299,0),(7,0),(3,0),(115,0),(53526312571,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_145 : safe 2572612445 2548062720 1 145 33 :=
  scan_sound 2572612445 2548062720 1 145 [(5,0),(3,0),(32354019941,0),(95,0),(3,0),(5,0),(56510628637,0),(3,0),(7,0),(205,0),(3,0),(79327556879,0),(13,0),(3,0),(49569793037,0),(5,0),(3,0),(21977782931,0),(65,0),(3,0),(5,0),(11,0),(3,0),(18643909751,0),(426795529,0),(3,0),(53355749429,0),(23712695791,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 2572612445 2548062720 1 := block (n:=81) (join z_1_1_1_1_21_49 z_1_1_1_1_21_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_49 : safe 2572612445 2548062720 2 49 48 :=
  scan_sound 2572612445 2548062720 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(2260933159777,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5282268448201,0),(3,0),(7296117050305,0),(7,0),(3,0),(4442519498233,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_145 : safe 2572612445 2548062720 2 145 33 :=
  scan_sound 2572612445 2548062720 2 145 [(5,0),(3,0),(7593013099153,0),(6098324999737,0),(3,0),(5,0),(8582699350657,0),(3,0),(7,0),(95,0),(3,0),(8499445144921,0),(13,0),(3,0),(4112532783841,0),(5,0),(3,0),(7181266734241,0),(14211660099409,0),(3,0),(5,0),(11,0),(3,0),(65,0),(5226284807497,0),(3,0),(95,0),(7253928745369,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 2572612445 2548062720 2 := block (n:=81) (join z_1_1_1_1_22_49 z_1_1_1_1_22_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_49 : safe 2572612445 2548062720 3 49 48 :=
  scan_sound 2572612445 2548062720 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(611507001739763,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(313427144439223,0),(3,0),(1118981070444395,0),(7,0),(3,0),(115,0),(934816024090771,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_145 : safe 2572612445 2548062720 3 145 33 :=
  scan_sound 2572612445 2548062720 3 145 [(5,0),(3,0),(1309424373852941,0),(1235,0),(3,0),(5,0),(339218404905013,0),(3,0),(7,0),(205,0),(3,0),(193860512408063,0),(13,0),(3,0),(205,0),(5,0),(3,0),(730249404878171,0),(65,0),(3,0),(5,0),(11,0),(3,0),(963904304578295,0),(745757112012937,0),(3,0),(293258860802813,0),(1356246445445791,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 2572612445 2548062720 3 := block (n:=81) (join z_1_1_1_1_23_49 z_1_1_1_1_23_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_49 : safe 2572612445 2548062720 4 49 48 :=
  scan_sound 2572612445 2548062720 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(56338977919676569,0),(45391926005413945,0),(3,0),(61790603461535497,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(63757648169061577,0),(3,0),(82720373301214969,0),(7,0),(3,0),(41318989945124905,0),(205,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_145 : safe 2572612445 2548062720 4 145 11 :=
  scan_sound 2572612445 2548062720 4 145 [(5,0),(3,0),(224032905412054681,0),(187006705309493929,0),(3,0),(5,0),(1435858147625593,0),(3,0),(7,0),(45815445129997177,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 2572612445 2548062720 4 := block (n:=59) (join z_1_1_1_1_24_49 z_1_1_1_1_24_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_49 : safe 2572612445 2548062720 5 49 12 :=
  scan_sound 2572612445 2548062720 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 2572612445 2548062720 5 := block (n:=12) z_1_1_1_1_25_49 (by decide)
private lemma b_1_1_1_1_26 : barrier 2572612445 2548062720 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 2572612445 2548062720 [] := by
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

private lemma row_1_1_1_1 : certified 1164605 1128960 [47] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 476042110249 (by decide)) (takeCase (fun _ => quick 42629886430247 (by decide)) (takeCase (fun _ => quick 1437677525217673 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_49 : safe 2244193835 2223083520 1 49 48 :=
  scan_sound 2244193835 2223083520 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(37969338221,0),(17301612907,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(22411400689,0),(3,0),(2747719685,0),(7,0),(3,0),(115,0),(43890950797,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_145 : safe 2244193835 2223083520 1 145 34 :=
  scan_sound 2244193835 2223083520 1 145 [(5,0),(3,0),(36111161747,0),(95,0),(3,0),(5,0),(34695895579,0),(3,0),(7,0),(205,0),(3,0),(65157850073,0),(13,0),(3,0),(33769221035,0),(5,0),(3,0),(28866743477,0),(65,0),(3,0),(5,0),(11,0),(3,0),(52892107313,0),(14701324111,0),(3,0),(28788540227,0),(24133474297,0),(3,0),(7,0),(5,0),(3,0),(11,0),(64323133909,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2244193835 2223083520 1 := block (n:=82) (join z_1_1_1_2_11_49 z_1_1_1_2_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_49 : safe 2244193835 2223083520 2 49 48 :=
  scan_sound 2244193835 2223083520 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(2052476803639,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3007808917903,0),(3,0),(2085863876311,0),(7,0),(3,0),(5881600320991,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_145 : safe 2244193835 2223083520 2 145 34 :=
  scan_sound 2244193835 2223083520 2 145 [(5,0),(3,0),(9927169666951,0),(2696984605087,0),(3,0),(5,0),(7672085052439,0),(3,0),(7,0),(95,0),(3,0),(4888546146175,0),(13,0),(3,0),(8749450080439,0),(5,0),(3,0),(3334930612471,0),(4459959244999,0),(3,0),(5,0),(11,0),(3,0),(65,0),(4116867472399,0),(3,0),(95,0),(2695975342399,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2244193835 2223083520 2 := block (n:=82) (join z_1_1_1_2_12_49 z_1_1_1_2_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_49 : safe 2244193835 2223083520 3 49 48 :=
  scan_sound 2244193835 2223083520 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(5584673076821,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(132533275952881,0),(3,0),(790498494449693,0),(7,0),(3,0),(115,0),(593626635081397,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_145 : safe 2244193835 2223083520 3 145 34 :=
  scan_sound 2244193835 2223083520 3 145 [(5,0),(3,0),(356451271986347,0),(1235,0),(3,0),(5,0),(323788171202371,0),(3,0),(7,0),(205,0),(3,0),(666161401431401,0),(13,0),(3,0),(205,0),(5,0),(3,0),(1689270939285677,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1999740830972849,0),(2598266233372879,0),(3,0),(2193184971270971,0),(1519751873303497,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3146794016900365,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2244193835 2223083520 3 := block (n:=82) (join z_1_1_1_2_13_49 z_1_1_1_2_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_49 : safe 2244193835 2223083520 4 49 48 :=
  scan_sound 2244193835 2223083520 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(29062255118021695,0),(3593420883464095,0),(3,0),(7861579558682191,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(102216157764903055,0),(3,0),(83739715787727583,0),(7,0),(3,0),(78503625289994287,0),(205,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_145 : safe 2244193835 2223083520 4 145 14 :=
  scan_sound 2244193835 2223083520 4 145 [(5,0),(3,0),(169545445702604863,0),(106782074738950063,0),(3,0),(5,0),(43570466065992031,0),(3,0),(7,0),(15330346065674335,0),(3,0),(130188904112098159,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2244193835 2223083520 4 := block (n:=62) (join z_1_1_1_2_14_49 z_1_1_1_2_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_49 : safe 2244193835 2223083520 5 49 12 :=
  scan_sound 2244193835 2223083520 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 2244193835 2223083520 5 := block (n:=12) z_1_1_1_2_15_49 (by decide)
private lemma b_1_1_1_2_16 : barrier 2244193835 2223083520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2244193835 2223083520 [] := by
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
private lemma z_1_1_1_2_21_49 : safe 105477110245 104531239680 1 49 48 :=
  scan_sound 105477110245 104531239680 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(749324887007,0),(3,0),(1392891236875,0),(7,0),(3,0),(115,0),(1024549503491,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_21_145 : safe 105477110245 104531239680 1 145 39 :=
  scan_sound 105477110245 104531239680 1 145 [(5,0),(3,0),(2583388302301,0),(95,0),(3,0),(5,0),(793099571669,0),(3,0),(7,0),(205,0),(3,0),(1564332300919,0),(13,0),(3,0),(801682478917,0),(5,0),(3,0),(1190365916251,0),(65,0),(3,0),(5,0),(11,0),(3,0),(3566535093151,0),(1431368809697,0),(3,0),(519998146861,0),(4066943166551,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2629624835387,0),(3,0),(5,0),(7,0),(3,0),(13,0)] (by decide)
private lemma b_1_1_1_2_21 : barrier 105477110245 104531239680 1 := block (n:=87) (join z_1_1_1_2_21_49 z_1_1_1_2_21_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_22_49 : safe 105477110245 104531239680 2 49 48 :=
  scan_sound 105477110245 104531239680 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(49885573913249,0),(3,0),(64297983519449,0),(7,0),(3,0),(341890951007825,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_22_145 : safe 105477110245 104531239680 2 145 39 :=
  scan_sound 105477110245 104531239680 2 145 [(5,0),(3,0),(430352808484649,0),(322030575133073,0),(3,0),(5,0),(197561903900825,0),(3,0),(7,0),(95,0),(3,0),(485955821716145,0),(13,0),(3,0),(197812180406009,0),(5,0),(3,0),(568437019947449,0),(491931815219177,0),(3,0),(5,0),(11,0),(3,0),(65,0),(732302261706017,0),(3,0),(95,0),(310901596534769,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0)] (by decide)
private lemma b_1_1_1_2_22 : barrier 105477110245 104531239680 2 := block (n:=87) (join z_1_1_1_2_22_49 z_1_1_1_2_22_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_23_49 : safe 105477110245 104531239680 3 49 48 :=
  scan_sound 105477110245 104531239680 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(26449894843548383,0),(3,0),(27757991501124979,0),(7,0),(3,0),(115,0),(6158996557795931,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_23_145 : safe 105477110245 104531239680 3 145 39 :=
  scan_sound 105477110245 104531239680 3 145 [(5,0),(3,0),(12737988836012101,0),(1235,0),(3,0),(5,0),(60237713596245293,0),(3,0),(7,0),(205,0),(3,0),(84040859018966503,0),(13,0),(3,0),(205,0),(5,0),(3,0),(22080743404270051,0),(65,0),(3,0),(5,0),(11,0),(3,0),(60505693921405471,0),(66050424888674657,0),(3,0),(47836710764447413,0),(66590418217231751,0),(3,0),(7,0),(5,0),(3,0),(11,0),(72999405672881027,0),(3,0),(5,0),(7,0),(3,0),(13,0)] (by decide)
private lemma b_1_1_1_2_23 : barrier 105477110245 104531239680 3 := block (n:=87) (join z_1_1_1_2_23_49 z_1_1_1_2_23_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_24_49 : safe 105477110245 104531239680 4 49 16 :=
  scan_sound 105477110245 104531239680 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_1_1_2_24 : barrier 105477110245 104531239680 4 := block (n:=16) z_1_1_1_2_24_49 (by decide)
private lemma b_1_1_1_2_25 : barrier 105477110245 104531239680 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_26 : barrier 105477110245 104531239680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_2 : certified 105477110245 104531239680 [] := by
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

private lemma row_1_1_1_2 : certified 47748805 46314240 [47] := branch (takeCase row_1_1_1_2_1 (takeCase row_1_1_1_2_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 33485198795777 (by decide)) (takeCase (fun _ => quick 973576178496463 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 1957701005 1898910720 [47] := branch (takeCase (fun _ => quick 9960227831 (by decide)) (takeCase (fun _ => quick 813212363449 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1759370875174681 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 80265741205 77855366400 [47] := branch (takeCase (fun _ => quick 689873594143 (by decide)) (takeCase (fun _ => quick 15274661275409 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 3290895389405 3192070049280 [47] := branch (takeCase (fun _ => quick 6289521481223 (by decide)) (takeCase (fun _ => quick 1112753606016937 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 134926710965605 130874872047360 [47] := branch (takeCase (fun _ => quick 1183401475041967 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [41, 47] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_49 : safe 1258938005 1248629760 1 49 48 :=
  scan_sound 1258938005 1248629760 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(17097488335,0),(3,0),(24856416443,0),(7,0),(3,0),(115,0),(8377596979,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_145 : safe 1258938005 1248629760 1 145 48 :=
  scan_sound 1258938005 1248629760 1 145 [(5,0),(3,0),(32301893549,0),(95,0),(3,0),(5,0),(4216798501,0),(3,0),(7,0),(205,0),(3,0),(1446100967,0),(13,0),(3,0),(22459537301,0),(5,0),(3,0),(28436748299,0),(65,0),(3,0),(5,0),(11,0),(3,0),(15887088527,0),(23061551857,0),(3,0),(42381226493,0),(30899577799,0),(3,0),(7,0),(5,0),(3,0),(11,0),(7256320747,0),(3,0),(5,0),(7,0),(3,0),(13,0),(20523503983,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(55277263199,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_241 : safe 1258938005 1248629760 1 241 2 :=
  scan_sound 1258938005 1248629760 1 241 [(22994533057,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1258938005 1248629760 1 := block (n:=98) (join z_1_1_2_1_11_49 (join z_1_1_2_1_11_145 z_1_1_2_1_11_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_49 : safe 1258938005 1248629760 2 49 48 :=
  scan_sound 1258938005 1248629760 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3862960540849,0),(3,0),(1111883898217,0),(7,0),(3,0),(491834511457,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_145 : safe 1258938005 1248629760 2 145 48 :=
  scan_sound 1258938005 1248629760 2 145 [(5,0),(3,0),(3444505837753,0),(5423593306273,0),(3,0),(5,0),(4097818179625,0),(3,0),(7,0),(95,0),(3,0),(4213570346689,0),(13,0),(3,0),(722356042633,0),(5,0),(3,0),(314379682633,0),(8147453077369,0),(3,0),(5,0),(11,0),(3,0),(65,0),(847413766705,0),(3,0),(95,0),(9582018326785,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(5715006613873,0),(3,0),(5773293238057,0),(10396532075161,0),(3,0),(8820745797025,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_241 : safe 1258938005 1248629760 2 241 2 :=
  scan_sound 1258938005 1248629760 2 241 [(6620068240081,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1258938005 1248629760 2 := block (n:=98) (join z_1_1_2_1_12_49 (join z_1_1_2_1_12_145 z_1_1_2_1_12_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_49 : safe 1258938005 1248629760 3 49 48 :=
  scan_sound 1258938005 1248629760 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(300373430372047,0),(3,0),(95190133133987,0),(7,0),(3,0),(115,0),(571540798688779,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_145 : safe 1258938005 1248629760 3 145 48 :=
  scan_sound 1258938005 1248629760 3 145 [(5,0),(3,0),(235522482009749,0),(1235,0),(3,0),(5,0),(797297814146557,0),(3,0),(7,0),(205,0),(3,0),(2177270520407,0),(13,0),(3,0),(205,0),(5,0),(3,0),(429257633021459,0),(65,0),(3,0),(5,0),(11,0),(3,0),(878090373194255,0),(114374667649393,0),(3,0),(454276477350917,0),(634133129540599,0),(3,0),(7,0),(5,0),(3,0),(11,0),(520733439269299,0),(3,0),(5,0),(7,0),(3,0),(13,0),(860242995103663,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_241 : safe 1258938005 1248629760 3 241 2 :=
  scan_sound 1258938005 1248629760 3 241 [(1953446236058593,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1258938005 1248629760 3 := block (n:=98) (join z_1_1_2_1_13_49 (join z_1_1_2_1_13_145 z_1_1_2_1_13_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_49 : safe 1258938005 1248629760 4 49 48 :=
  scan_sound 1258938005 1248629760 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(20179388762680753,0),(3,0),(53758625746846561,0),(7,0),(3,0),(22591260913717777,0),(205,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_145 : safe 1258938005 1248629760 4 145 24 :=
  scan_sound 1258938005 1248629760 4 145 [(5,0),(3,0),(53210588272157185,0),(108645520426277521,0),(3,0),(5,0),(83371758304049377,0),(3,0),(7,0),(146434429343966689,0),(3,0),(21488698411718353,0),(13,0),(3,0),(162082146606957985,0),(5,0),(3,0),(212142016573093153,0),(98789891881991041,0),(3,0),(5,0),(11,0),(3,0),(227617911071886001,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1258938005 1248629760 4 := block (n:=72) (join z_1_1_2_1_14_49 z_1_1_2_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_49 : safe 1258938005 1248629760 5 49 16 :=
  scan_sound 1258938005 1248629760 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1258938005 1248629760 5 := block (n:=16) z_1_1_2_1_15_49 (by decide)
private lemma b_1_1_2_1_16 : barrier 1258938005 1248629760 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1258938005 1248629760 [] := by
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

private lemma row_1_1_2_1 : certified 26785915 26013120 [47] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 3792786527 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 16894635340607 (by decide)) (takeCase (fun _ => quick 1027272525125233 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_49 : safe 51616458205 51223549440 1 49 48 :=
  scan_sound 51616458205 51223549440 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(922138523203,0),(7,0),(3,0),(115,0),(1148842196219,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_145 : safe 51616458205 51223549440 1 145 48 :=
  scan_sound 51616458205 51223549440 1 145 [(5,0),(3,0),(761647138789,0),(95,0),(3,0),(5,0),(717747365021,0),(3,0),(7,0),(205,0),(3,0),(1665622098319,0),(13,0),(3,0),(190531814797,0),(5,0),(3,0),(1422095412499,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1837368112375,0),(360818991497,0),(3,0),(1896855662005,0),(274263024239,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2133010058483,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1566359443415,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1301698231879,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_241 : safe 51616458205 51223549440 1 241 11 :=
  scan_sound 51616458205 51223549440 1 241 [(1298972499161,0),(3,0),(5,0),(13,0),(3,0),(583640951947,0),(11,0),(3,0),(567384155977,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 51616458205 51223549440 1 := block (n:=107) (join z_1_1_2_2_11_49 (join z_1_1_2_2_11_145 z_1_1_2_2_11_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_49 : safe 51616458205 51223549440 2 49 48 :=
  scan_sound 51616458205 51223549440 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(189201026201465,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_145 : safe 51616458205 51223549440 2 145 48 :=
  scan_sound 51616458205 51223549440 2 145 [(5,0),(3,0),(23133334997009,0),(103094524226489,0),(3,0),(5,0),(22872330179585,0),(3,0),(7,0),(95,0),(3,0),(81003729976025,0),(13,0),(3,0),(94846388611169,0),(5,0),(3,0),(100401007831073,0),(159506658575057,0),(3,0),(5,0),(11,0),(3,0),(65,0),(264733984546505,0),(3,0),(95,0),(321213291301145,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(266118462758921,0),(3,0),(43817327490305,0),(276152389350641,0),(3,0),(343844294257337,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_241 : safe 51616458205 51223549440 2 241 11 :=
  scan_sound 51616458205 51223549440 2 241 [(208627089247337,0),(3,0),(5,0),(13,0),(3,0),(460579665956273,0),(11,0),(3,0),(319002980780105,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 51616458205 51223549440 2 := block (n:=107) (join z_1_1_2_2_12_49 (join z_1_1_2_2_12_145 z_1_1_2_2_12_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_49 : safe 51616458205 51223549440 3 49 48 :=
  scan_sound 51616458205 51223549440 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(12151095522353939,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_145 : safe 51616458205 51223549440 3 145 48 :=
  scan_sound 51616458205 51223549440 3 145 [(5,0),(3,0),(21314073341698189,0),(1235,0),(3,0),(5,0),(4042043147581877,0),(3,0),(7,0),(205,0),(3,0),(30632512563525247,0),(13,0),(3,0),(205,0),(5,0),(3,0),(45618594902844379,0),(65,0),(3,0),(5,0),(11,0),(3,0),(54491934853085047,0),(56067291220158473,0),(3,0),(37585154162972797,0),(2828445276452639,0),(3,0),(7,0),(5,0),(3,0),(11,0),(79674317648557691,0),(3,0),(5,0),(7,0),(3,0),(13,0),(80760205386163223,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_241 : safe 51616458205 51223549440 3 241 11 :=
  scan_sound 51616458205 51223549440 3 241 [(105322378280312057,0),(3,0),(5,0),(13,0),(3,0),(141949946336443459,0),(11,0),(3,0),(160055533459048777,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 51616458205 51223549440 3 := block (n:=107) (join z_1_1_2_2_13_49 (join z_1_1_2_2_13_145 z_1_1_2_2_13_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_49 : safe 51616458205 51223549440 4 49 22 :=
  scan_sound 51616458205 51223549440 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 51616458205 51223549440 4 := block (n:=22) z_1_1_2_2_14_49 (by decide)
private lemma b_1_1_2_2_15 : barrier 51616458205 51223549440 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 51616458205 51223549440 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 51616458205 51223549440 [] := by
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

private lemma row_1_1_2_2 : certified 1098222515 1067157280 [47] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 61047570663 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 397436032325511 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 45027123115 43754067840 [47] := branch (takeCase (fun _ => quick 127412387617 (by decide)) (takeCase (fun _ => quick 33804218159 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 1846112047715 1793917400800 [47] := branch (takeCase (fun _ => quick 3703413791801 (by decide)) (takeCase (fun _ => quick 563094047010903 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 75690593956315 73550614052160 [47] := branch (takeCase (fun _ => quick 626252272684945 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [41, 47] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_49 : safe 28955574115 28720742400 1 49 48 :=
  scan_sound 28955574115 28720742400 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(429272867081,0),(3,0),(725735438077,0),(7,0),(3,0),(115,0),(92195224133,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_145 : safe 28955574115 28720742400 1 145 48 :=
  scan_sound 28955574115 28720742400 1 145 [(5,0),(3,0),(854335673563,0),(95,0),(3,0),(5,0),(292365805091,0),(3,0),(7,0),(205,0),(3,0),(360849117361,0),(13,0),(3,0),(801955833139,0),(5,0),(3,0),(712113630253,0),(65,0),(3,0),(5,0),(11,0),(3,0),(501003719497,0),(828853533239,0),(3,0),(497991130891,0),(1085643765713,0),(3,0),(7,0),(5,0),(3,0),(11,0),(379358530637,0),(3,0),(5,0),(7,0),(3,0),(13,0),(750577055849,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(860684695033,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_241 : safe 28955574115 28720742400 1 241 3 :=
  scan_sound 28955574115 28720742400 1 241 [(985442986727,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 28955574115 28720742400 1 := block (n:=99) (join z_1_1_3_1_11_49 (join z_1_1_3_1_11_145 z_1_1_3_1_11_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_49 : safe 28955574115 28720742400 2 49 48 :=
  scan_sound 28955574115 28720742400 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(45813914049143,0),(3,0),(45548043113087,0),(7,0),(3,0),(29226878725703,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_145 : safe 28955574115 28720742400 2 145 48 :=
  scan_sound 28955574115 28720742400 2 145 [(5,0),(3,0),(123853468709807,0),(27576972620807,0),(3,0),(5,0),(79186083194303,0),(3,0),(7,0),(95,0),(3,0),(123722107254503,0),(13,0),(3,0),(60183821392223,0),(5,0),(3,0),(109355525443487,0),(28471528831727,0),(3,0),(5,0),(11,0),(3,0),(65,0),(151844996448503,0),(3,0),(95,0),(96339588242087,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(111212141070263,0),(3,0),(21620712801983,0),(68529919754447,0),(3,0),(248856218150663,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_241 : safe 28955574115 28720742400 2 241 3 :=
  scan_sound 28955574115 28720742400 2 241 [(203666663041367,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 28955574115 28720742400 2 := block (n:=99) (join z_1_1_3_1_12_49 (join z_1_1_3_1_12_145 z_1_1_3_1_12_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_49 : safe 28955574115 28720742400 3 49 48 :=
  scan_sound 28955574115 28720742400 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2452595709831689,0),(3,0),(6318741855620437,0),(7,0),(3,0),(115,0),(13832052433315373,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_145 : safe 28955574115 28720742400 3 145 48 :=
  scan_sound 28955574115 28720742400 3 145 [(5,0),(3,0),(9771401923558963,0),(1235,0),(3,0),(5,0),(8439741899336459,0),(3,0),(7,0),(205,0),(3,0),(7545966949261249,0),(13,0),(3,0),(205,0),(5,0),(3,0),(24803671704818533,0),(65,0),(3,0),(5,0),(11,0),(3,0),(8242537829380297,0),(22550615211915191,0),(3,0),(13425969914430019,0),(38617955456218913,0),(3,0),(7,0),(5,0),(3,0),(11,0),(33189651038484677,0),(3,0),(5,0),(7,0),(3,0),(13,0),(31865363578936361,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_241 : safe 28955574115 28720742400 3 241 3 :=
  scan_sound 28955574115 28720742400 3 241 [(11498651213598407,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 28955574115 28720742400 3 := block (n:=99) (join z_1_1_3_1_13_49 (join z_1_1_3_1_13_145 z_1_1_3_1_13_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_49 : safe 28955574115 28720742400 4 49 27 :=
  scan_sound 28955574115 28720742400 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 28955574115 28720742400 4 := block (n:=27) z_1_1_3_1_14_49 (by decide)
private lemma b_1_1_3_1_15 : barrier 28955574115 28720742400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 28955574115 28720742400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 28955574115 28720742400 [] := by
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

private lemma row_1_1_3_1 : certified 616076045 598348800 [47] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 204066237241 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 576026926717849 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 25259117845 24546547200 [47] := branch (takeCase (fun _ => quick 212391951007 (by decide)) (takeCase (fun _ => quick 6838277718161 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 71912204555249 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_3 : certified 1035623831645 1006422681600 [47] := branch (takeCase (fun _ => quick 7342699519367 (by decide)) (takeCase (fun _ => quick 368656821854761 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_4 : certified 42460577097445 41263344192000 [47] := branch (takeCase (fun _ => quick 185325451404847 (by decide)) (takeCase (fun _ => quick 7189383822476801 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_5 : certified 1740883660995245 1691797126118400 [47] := branch (takeCase (fun _ => quick 12515050506559127 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [41, 47] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 14169749035 13762069440 [47] := branch (takeCase (fun _ => quick 65174372257 (by decide)) (takeCase (fun _ => quick 6190101472943 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13299645527035727 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_4_2 : certified 580959710435 564572515360 [47] := branch (takeCase (fun _ => quick 4290291609785 (by decide)) (takeCase (fun _ => quick 138486024586711 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3 : certified 23819348127835 23147800798080 [47] := branch (takeCase (fun _ => quick 99897003127825 (by decide)) (takeCase (fun _ => quick 7914536287335359 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 976593273241235 949060160389600 [47] := branch (takeCase (fun _ => quick 7101826996752809 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [41, 47] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 325904227805 316527644160 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 13362073340005 12985169783040 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 547845006940205 532399497477120 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [41, 47] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7495797239515 7280135862720 [47] := branch (takeCase (fun _ => quick 57601116248209 (by decide)) (takeCase (fun _ => quick 3082210032069503 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 307327686820115 298658906939680 [47] := branch (takeCase (fun _ => quick 159690786052649 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [41, 47] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 172403336508845 167443124889600 [47] := branch (takeCase (fun _ => quick 961509285166487 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [41, 47] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [41, 47] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 41, 47] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_49 : safe 1039992265 1032321024 1 49 48 :=
  scan_sound 1039992265 1032321024 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(23,0),(20714641847,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_145 : safe 1039992265 1032321024 1 145 48 :=
  scan_sound 1039992265 1032321024 1 145 [(5,0),(3,0),(26640712873,0),(19,0),(3,0),(5,0),(150779269313,0),(3,0),(7,0),(41,0),(3,0),(22434041179,0),(13,0),(3,0),(46145262193,0),(5,0),(3,0),(860378287,0),(13,0),(3,0),(5,0),(11,0),(3,0),(107432653795,0),(196168732829,0),(3,0),(71807547577,0),(23059592123,0),(3,0),(7,0),(5,0),(3,0),(11,0),(119187508751,0),(3,0),(5,0),(7,0),(3,0),(13,0),(75128833091,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(20962534771,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_241 : safe 1039992265 1032321024 1 241 15 :=
  scan_sound 1039992265 1032321024 1 241 [(89701354541,0),(3,0),(5,0),(13,0),(3,0),(185246865031,0),(11,0),(3,0),(24603728221,0),(7,0),(3,0),(33839663227,0),(5,0),(3,0),(42433328785,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1039992265 1032321024 1 := block (n:=111) (join z_1_2_1_1_11_49 (join z_1_2_1_1_11_145 z_1_2_1_1_11_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_49 : safe 1039992265 1032321024 2 49 48 :=
  scan_sound 1039992265 1032321024 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(8014537005389,0),(13,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_145 : safe 1039992265 1032321024 2 145 48 :=
  scan_sound 1039992265 1032321024 2 145 [(5,0),(3,0),(6425795191493,0),(18799075020941,0),(3,0),(5,0),(12069352047989,0),(3,0),(7,0),(19,0),(3,0),(23618977937453,0),(13,0),(3,0),(16551213124949,0),(5,0),(3,0),(9312267104789,0),(26205750905477,0),(3,0),(5,0),(11,0),(3,0),(13,0),(33078405972701,0),(3,0),(19,0),(18307182791021,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(48310863777053,0),(3,0),(21013533384821,0),(4806204265253,0),(3,0),(18068146880909,0),(5,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_241 : safe 1039992265 1032321024 2 241 15 :=
  scan_sound 1039992265 1032321024 2 241 [(32301315815165,0),(3,0),(5,0),(13,0),(3,0),(61839424262885,0),(11,0),(3,0),(22383675505757,0),(7,0),(3,0),(13,0),(5,0),(3,0),(13,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1039992265 1032321024 2 := block (n:=111) (join z_1_2_1_1_12_49 (join z_1_2_1_1_12_145 z_1_2_1_1_12_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_49 : safe 1039992265 1032321024 3 49 48 :=
  scan_sound 1039992265 1032321024 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(546858288534191,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_145 : safe 1039992265 1032321024 3 145 48 :=
  scan_sound 1039992265 1032321024 3 145 [(5,0),(3,0),(295586041898353,0),(247,0),(3,0),(5,0),(262469411933369,0),(3,0),(7,0),(205,0),(3,0),(23438338805515,0),(13,0),(3,0),(205,0),(5,0),(3,0),(732541773358615,0),(13,0),(3,0),(5,0),(11,0),(3,0),(4547399933433955,0),(891845858641181,0),(3,0),(1456680275422753,0),(204921730447403,0),(3,0),(7,0),(5,0),(3,0),(11,0),(5073973202479415,0),(3,0),(5,0),(7,0),(3,0),(13,0),(958371180993923,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_241 : safe 1039992265 1032321024 3 241 15 :=
  scan_sound 1039992265 1032321024 3 241 [(1901672367857357,0),(3,0),(5,0),(13,0),(3,0),(768148368319903,0),(11,0),(3,0),(796919723589469,0),(7,0),(3,0),(772385809349227,0),(5,0),(3,0),(474460965475753,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1039992265 1032321024 3 := block (n:=111) (join z_1_2_1_1_13_49 (join z_1_2_1_1_13_145 z_1_2_1_1_13_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_49 : safe 1039992265 1032321024 4 49 48 :=
  scan_sound 1039992265 1032321024 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(201009484130476349,0),(41,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_145 : safe 1039992265 1032321024 4 145 28 :=
  scan_sound 1039992265 1032321024 4 145 [(5,0),(3,0),(276005779334835821,0),(88544701504757693,0),(3,0),(5,0),(382473678656703437,0),(3,0),(7,0),(429673127896361165,0),(3,0),(760026616322223869,0),(13,0),(3,0),(787109360192340365,0),(5,0),(3,0),(841875354284914445,0),(45266382978353645,0),(3,0),(5,0),(11,0),(3,0),(236973001156179293,0),(653730380423368541,0),(3,0),(857338337020968365,0),(613694367932948861,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1039992265 1032321024 4 := block (n:=76) (join z_1_2_1_1_14_49 z_1_2_1_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_49 : safe 1039992265 1032321024 5 49 17 :=
  scan_sound 1039992265 1032321024 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1039992265 1032321024 5 := block (n:=17) z_1_2_1_1_15_49 (by decide)
private lemma b_1_2_1_1_16 : barrier 1039992265 1032321024 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1039992265 1032321024 [] := by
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

private lemma row_1_2_1_1 : certified 22127495 21506688 [47] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 26288916019 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 53023941991507 (by decide)) (takeCase (fun _ => quick 522293408994845 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 907227295 882286272 [47] := branch (takeCase (fun _ => quick 7133210389 (by decide)) (takeCase (fun _ => quick 938528922875 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3311699751726299 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 37196319095 36174249216 [47] := branch (takeCase (fun _ => quick 637119049997 (by decide)) (takeCase (fun _ => quick 47739705078403 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1525049082895 1483144729920 [47] := branch (takeCase (fun _ => quick 6408975758917 (by decide)) (takeCase (fun _ => quick 18375885737291 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 62527012398695 60808934438784 [47] := branch (takeCase (fun _ => quick 639417052049597 (by decide)) (takeCase (fun _ => quick 69544092823973203 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_6 : certified 2563607508346495 2493166312502208 [47] := branch (takeCase (fun _ => quick 40085197790474869 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [41, 47] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_49 : safe 23919822095 23786396928 1 49 48 :=
  scan_sound 23919822095 23786396928 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_145 : safe 23919822095 23786396928 1 145 48 :=
  scan_sound 23919822095 23786396928 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(681907885865,0),(13,0),(3,0),(5,0),(11,0),(3,0),(3436644670997,0),(2039168114539,0),(3,0),(2847312359855,0),(834265191421,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2370925226185,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2281314708661,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(615815676677,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_241 : safe 23919822095 23786396928 1 241 48 :=
  scan_sound 23919822095 23786396928 1 241 [(5410819812955,0),(3,0),(5,0),(13,0),(3,0),(731935666961,0),(11,0),(3,0),(2203672503467,0),(7,0),(3,0),(1482133822781,0),(5,0),(3,0),(1012431105431,0),(2394049760677,0),(3,0),(5,0),(3944554699711,0),(3,0),(47,0),(4790191011505,0),(3,0),(7,0),(17,0),(3,0),(1520345952911,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(5139067941289,0),(3,0),(13,0),(4506311461891,0),(3,0),(170299191047,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(3529554060577,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_337 : safe 23919822095 23786396928 1 337 11 :=
  scan_sound 23919822095 23786396928 1 337 [(13,0),(3,0),(11,0),(7,0),(3,0),(3189678225905,0),(616099572391,0),(3,0),(1029861227147,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 23919822095 23786396928 1 := block (n:=155) (join (join z_1_2_2_1_11_49 z_1_2_2_1_11_145) (join z_1_2_2_1_11_241 z_1_2_2_1_11_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_49 : safe 23919822095 23786396928 2 49 48 :=
  scan_sound 23919822095 23786396928 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_145 : safe 23919822095 23786396928 2 145 48 :=
  scan_sound 23919822095 23786396928 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(78149687298499,0),(3,0),(5,0),(11,0),(3,0),(13,0),(423892416348715,0),(3,0),(19,0),(236825265521179,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(363540294332395,0),(3,0),(92479986814291,0),(755132134498339,0),(3,0),(240711600258811,0),(5,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_241 : safe 23919822095 23786396928 2 241 48 :=
  scan_sound 23919822095 23786396928 2 241 [(1269591185751307,0),(3,0),(5,0),(13,0),(3,0),(1139123704008547,0),(11,0),(3,0),(1204554306549163,0),(7,0),(3,0),(13,0),(5,0),(3,0),(13,0),(691907723518987,0),(3,0),(5,0),(19,0),(3,0),(1132559340383707,0),(904609483149091,0),(3,0),(7,0),(17,0),(3,0),(988340534943907,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(512085721373875,0),(3,0),(19,0),(2139242940952603,0),(3,0),(852777908880019,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(758194663576003,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_337 : safe 23919822095 23786396928 2 337 11 :=
  scan_sound 23919822095 23786396928 2 337 [(2458276099947211,0),(3,0),(11,0),(7,0),(3,0),(13,0),(19,0),(3,0),(19,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 23919822095 23786396928 2 := block (n:=155) (join (join z_1_2_2_1_12_49 z_1_2_2_1_12_145) (join z_1_2_2_1_12_241 z_1_2_2_1_12_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_49 : safe 23919822095 23786396928 3 49 48 :=
  scan_sound 23919822095 23786396928 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_145 : safe 23919822095 23786396928 3 145 48 :=
  scan_sound 23919822095 23786396928 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(11,0),(3,0),(78231585998744981,0),(24473201136832747,0),(3,0),(25571714321701511,0),(12463100373573901,0),(3,0),(7,0),(5,0),(3,0),(11,0),(29645969945787361,0),(3,0),(5,0),(7,0),(3,0),(13,0),(18720121423783285,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_241 : safe 23919822095 23786396928 3 241 48 :=
  scan_sound 23919822095 23786396928 3 241 [(18115214530644667,0),(3,0),(5,0),(13,0),(3,0),(337179163847068601,0),(11,0),(3,0),(42783704234058923,0),(7,0),(3,0),(65944097132345549,0),(5,0),(3,0),(15052543612052543,0),(341170669635697477,0),(3,0),(5,0),(48244834265561911,0),(3,0),(611,0),(1724969966623129,0),(3,0),(7,0),(17,0),(3,0),(74635410462153767,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(143763106609893619,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(829704427838805097,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_337 : safe 23919822095 23786396928 3 337 4 :=
  scan_sound 23919822095 23786396928 3 337 [(2665,0),(3,0),(11,0),(7,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 23919822095 23786396928 3 := block (n:=148) (join (join z_1_2_2_1_13_49 z_1_2_2_1_13_145) (join z_1_2_2_1_13_241 z_1_2_2_1_13_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_49 : safe 23919822095 23786396928 4 49 29 :=
  scan_sound 23919822095 23786396928 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 23919822095 23786396928 4 := block (n:=29) z_1_2_2_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_15_49 : safe 23919822095 23786396928 5 49 1 :=
  scan_sound 23919822095 23786396928 5 49 [(7,0)] (by decide)
private lemma b_1_2_2_1_15 : barrier 23919822095 23786396928 5 := block (n:=1) z_1_2_2_1_15_49 (by decide)
private lemma b_1_2_2_1_16 : barrier 23919822095 23786396928 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 23919822095 23786396928 [] := by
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

private lemma row_1_2_2_1 : certified 508932385 495549936 [47] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 1002468636149 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 209766722651621 (by decide)) (takeCase (fun _ => quick 56262601328736235 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_2_2 : certified 20866227785 20329346184 [47] := branch (takeCase (fun _ => quick 236149096115 (by decide)) (takeCase (fun _ => quick 1061717911141 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 46842119783824573 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_3 : certified 855515339185 833514992352 [47] := branch (takeCase (fun _ => quick 6450989254267 (by decide)) (takeCase (fun _ => quick 519754048195061 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_4 : certified 35076128906585 34174126485240 [47] := branch (takeCase (fun _ => quick 116531404124291 (by decide)) (takeCase (fun _ => quick 13699905552305797 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5 : certified 1438121285169985 1401139197693648 [47] := branch (takeCase (fun _ => quick 39490155325449547 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [41, 47] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 11705444855 11398544640 [47] := branch (takeCase (fun _ => quick 26026951565 (by decide)) (takeCase (fun _ => quick 4474409779459 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 160636996800547 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_2 : certified 479923239055 467611724160 [47] := branch (takeCase (fun _ => quick 1912476554437 (by decide)) (takeCase (fun _ => quick 128424982236491 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 19676852801255 19172352084480 [47] := branch (takeCase (fun _ => quick 157540948689725 (by decide)) (takeCase (fun _ => quick 3965828396317267 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 806750964851455 786066706857600 [47] := branch (takeCase (fun _ => quick 6925316717309173 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [41, 47] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 269225231665 262167422832 [47] := branch (takeCase (fun _ => quick 11335842526459 (by decide)) (takeCase (fun _ => quick 516755635360085 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 11038234498265 10755106417608 [47] := branch (takeCase (fun _ => quick 470687053305347 (by decide)) (takeCase (fun _ => quick 15952057145719189 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 452567614428865 440965605203424 [47] := branch (takeCase (fun _ => quick 4914540794687947 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [41, 47] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6192180328295 6029851621248 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 253879393460095 247367484366912 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [41, 47] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 142420147550785 138686588184816 [47] := branch (takeCase (fun _ => quick 1993957213628491 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [41, 47] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [41, 47] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 41, 47] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_49 : safe 19759853035 19616808960 1 49 48 :=
  scan_sound 19759853035 19616808960 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(53669452877,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_145 : safe 19759853035 19616808960 1 145 48 :=
  scan_sound 19759853035 19616808960 1 145 [(5,0),(3,0),(103256676307,0),(95,0),(3,0),(5,0),(605633224283,0),(3,0),(7,0),(205,0),(3,0),(110451898009,0),(13,0),(3,0),(278750190571,0),(5,0),(3,0),(267433968757,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(322854557425,0),(309913957007,0),(3,0),(711172941187,0),(564282819257,0),(3,0),(7,0),(5,0),(3,0),(11,0),(304152474005,0),(3,0),(5,0),(7,0),(3,0),(13,0),(475825393937,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(319474004257,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_241 : safe 19759853035 19616808960 1 241 18 :=
  scan_sound 19759853035 19616808960 1 241 [(247537175231,0),(3,0),(5,0),(13,0),(3,0),(913806362173,0),(11,0),(3,0),(10860908239,0),(7,0),(3,0),(938346476281,0),(5,0),(3,0),(345976982347,0),(324139816769,0),(3,0),(5,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 19759853035 19616808960 1 := block (n:=114) (join z_1_3_1_1_11_49 (join z_1_3_1_1_11_145 z_1_3_1_1_11_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_49 : safe 19759853035 19616808960 2 49 48 :=
  scan_sound 19759853035 19616808960 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_145 : safe 19759853035 19616808960 2 145 48 :=
  scan_sound 19759853035 19616808960 2 145 [(5,0),(3,0),(40068828402887,0),(66247680674015,0),(3,0),(5,0),(88017832115543,0),(3,0),(7,0),(95,0),(3,0),(92791856199359,0),(13,0),(3,0),(48375823067639,0),(5,0),(3,0),(125002474760759,0),(905,0),(3,0),(5,0),(11,0),(3,0),(65,0),(73862631913295,0),(3,0),(95,0),(19375962382463,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(59866054704143,0),(3,0),(77076874085975,0),(152940080920295,0),(3,0),(123326059344863,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_241 : safe 19759853035 19616808960 2 241 18 :=
  scan_sound 19759853035 19616808960 2 241 [(150685697427119,0),(3,0),(5,0),(13,0),(3,0),(197063239983143,0),(11,0),(3,0),(131667315965903,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(254460278817455,0),(3,0),(5,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 19759853035 19616808960 2 := block (n:=114) (join z_1_3_1_1_12_49 (join z_1_3_1_1_12_145 z_1_3_1_1_12_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_49 : safe 19759853035 19616808960 3 49 48 :=
  scan_sound 19759853035 19616808960 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5813472895946357,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_145 : safe 19759853035 19616808960 3 145 48 :=
  scan_sound 19759853035 19616808960 3 145 [(5,0),(3,0),(11105105988099307,0),(1235,0),(3,0),(5,0),(10278819339506051,0),(3,0),(7,0),(205,0),(3,0),(6785807794242601,0),(13,0),(3,0),(205,0),(5,0),(3,0),(10363381387995757,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(20092202350456945,0),(14134812158864399,0),(3,0),(6972535667615611,0),(15829100430482057,0),(3,0),(7,0),(5,0),(3,0),(11,0),(18704629775007437,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21536620739443409,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_241 : safe 19759853035 19616808960 3 241 18 :=
  scan_sound 19759853035 19616808960 3 241 [(44514476001771935,0),(3,0),(5,0),(13,0),(3,0),(31708065095806405,0),(11,0),(3,0),(10401568646508751,0),(7,0),(3,0),(3306715913623369,0),(5,0),(3,0),(14092438211560147,0),(1439163688477793,0),(3,0),(5,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 19759853035 19616808960 3 := block (n:=114) (join z_1_3_1_1_13_49 (join z_1_3_1_1_13_145 z_1_3_1_1_13_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_49 : safe 19759853035 19616808960 4 49 32 :=
  scan_sound 19759853035 19616808960 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 19759853035 19616808960 4 := block (n:=32) z_1_3_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_15_49 : safe 19759853035 19616808960 5 49 1 :=
  scan_sound 19759853035 19616808960 5 49 [(7,0)] (by decide)
private lemma b_1_3_1_1_15 : barrier 19759853035 19616808960 5 := block (n:=1) z_1_3_1_1_15_49 (by decide)
private lemma b_1_3_1_1_16 : barrier 19759853035 19616808960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 19759853035 19616808960 [] := by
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

private lemma row_1_3_1_1 : certified 420422405 408683520 [47] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 46296585313 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 63195837693889 (by decide)) (takeCase (fun _ => quick 6467890812567311 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_2 : certified 17237318605 16765754880 [47] := branch (takeCase (fun _ => quick 80927108407 (by decide)) (takeCase (fun _ => quick 2301769391993 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 15443034403567577 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_3 : certified 706730062805 687405680640 [47] := branch (takeCase (fun _ => quick 2153436532319 (by decide)) (takeCase (fun _ => quick 97759804018897 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4 : certified 28975932575005 28183642636800 [47] := branch (takeCase (fun _ => quick 90498745985863 (by decide)) (takeCase (fun _ => quick 3571773618965609 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 1188013235575205 1155529357839360 [47] := branch (takeCase (fun _ => quick 2650075745869295 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [41, 47] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 9669715315 9416749440 [47] := branch (takeCase (fun _ => quick 7673750281 (by decide)) (takeCase (fun _ => quick 2849751794375 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 8307437463751271 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 396458327915 386310935360 [47] := branch (takeCase (fun _ => quick 211122352097 (by decide)) (takeCase (fun _ => quick 3801846265711 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 16254791444515 15838972558080 [47] := branch (takeCase (fun _ => quick 120658606618873 (by decide)) (takeCase (fun _ => quick 5764381021726295 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 666446449225115 649398099089600 [47] := branch (takeCase (fun _ => quick 2279702602219601 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [41, 47] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 222403452245 216602265600 [47] := branch (takeCase (fun _ => quick 22260400607 (by decide)) (takeCase (fun _ => quick 35191428947281 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 9118541542045 8885850086400 [47] := branch (takeCase (fun _ => quick 13337808573127 (by decide)) (takeCase (fun _ => quick 2708955574392041 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 373860203223845 364325010739200 [47] := branch (takeCase (fun _ => quick 1130594877430127 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [41, 47] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5115279401635 4981869137280 [47] := branch (takeCase (fun _ => quick 36015844112761 (by decide)) (takeCase (fun _ => quick 1168770813651671 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 209726455467035 204375250560320 [47] := branch (takeCase (fun _ => quick 330355305329873 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [41, 47] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 117651426237605 114583007185920 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [41, 47] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6_1 : certified 2705982803464915 2635409182304640 [47] := branch (takeCase (fun _ => quick 2290825067540713 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [41, 47] := branch (takeCase row_1_3_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [41, 47] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 41, 47] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 7988025695 7765043328 [47] := branch (takeCase (fun _ => quick 265544848085 (by decide)) (takeCase (fun _ => quick 11612241887803 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 9582852729275995 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 327509053495 318551658432 [47] := branch (takeCase (fun _ => quick 13562348441293 (by decide)) (takeCase (fun _ => quick 551518483589699 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 13427871193295 13060802877696 [47] := branch (takeCase (fun _ => quick 610787435260421 (by decide)) (takeCase (fun _ => quick 23508824075475211 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 550542718925095 535493102867520 [47] := branch (takeCase (fun _ => quick 3605207621812861 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [41, 47] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 183724590985 178919540016 [47] := branch (takeCase (fun _ => quick 5969021713651 (by decide)) (takeCase (fun _ => quick 235101651685133 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 7532708230385 7339961129704 [47] := branch (takeCase (fun _ => quick 159200693078459 (by decide)) (takeCase (fun _ => quick 12444465194251445 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 308841037445785 300942666306912 [47] := branch (takeCase (fun _ => quick 6742080098560579 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [41, 47] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4225665592655 4115472963840 [47] := branch (takeCase (fun _ => quick 3462096640133 (by decide)) (takeCase (fun _ => quick 186145577548939 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 173252289298855 168832378968960 [47] := branch (takeCase (fun _ => quick 1598184253636861 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [41, 47] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 97190308631065 94656201711792 [47] := branch (takeCase (fun _ => quick 751687881167299 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [41, 47] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5_1 : certified 2235377098514495 2177092962914688 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [41, 47] := branch (takeCase row_1_4_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [41, 47] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 41, 47] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 151772488205 147535879680 [47] := branch (takeCase (fun _ => quick 266835371639 (by decide)) (takeCase (fun _ => quick 36590808635449 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6222672016405 6052483825920 [47] := branch (takeCase (fun _ => quick 33298005132703 (by decide)) (takeCase (fun _ => quick 212210583847313 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 255129552672605 248155349621760 [47] := branch (takeCase (fun _ => quick 414616669294727 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [41, 47] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3490767228715 3399472560960 [47] := branch (takeCase (fun _ => quick 15850540412065 (by decide)) (takeCase (fun _ => quick 1219894410324911 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 143121456377315 139459314822240 [47] := branch (takeCase (fun _ => quick 764692264949177 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [41, 47] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 80287646260445 78194016230400 [47] := branch (takeCase (fun _ => quick 682209981921287 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [41, 47] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_4_1 : certified 1846615863990235 1798468520627520 [47] := branch (takeCase (fun _ => quick 16577896238720401 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [41, 47] := branch (takeCase row_1_5_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [41, 47] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 41, 47] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2883677275895 2803181770368 [47] := branch (takeCase (fun _ => quick 64236722932877 (by decide)) (takeCase (fun _ => quick 5321507528117635 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 118230768311695 114997195008192 [47] := branch (takeCase (fun _ => quick 3784201718078917 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [41, 47] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 66324577345585 64589979958896 [47] := branch (takeCase (fun _ => quick 1911394054212859 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_2 : certified 2719307671168985 2649727034980424 [47] := branch (takeCase (fun _ => quick 8294332208756483 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [41, 47] := branch (takeCase row_1_6_2_1 (takeCase row_1_6_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_3_1 : certified 1525465278948455 1485686338295040 [47] := branch (takeCase (fun _ => quick 11790653691989693 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [41, 47] := branch (takeCase row_1_6_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [41, 47] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 41, 47] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 54789868242005 53260453693440 [47] := branch (takeCase (fun _ => quick 87531221773535 (by decide)) (takeCase (fun _ => quick 22710080059247185 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_2 : certified 2246384597922205 2184946707471360 [47] := branch (takeCase (fun _ => quick 16631570278188487 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [41, 47] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2_1 : certified 1260166969566115 1227209620519680 [47] := branch (takeCase (fun _ => quick 6741484664704633 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [41, 47] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [41, 47] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 41, 47] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1041007496598095 1011948620231808 [47] := branch (takeCase (fun _ => quick 16696050478123397 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [41, 47] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [41, 47] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 41, 47] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [41, 47] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 41, 47] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [41, 47] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 41, 47] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 41, 47] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_49 : safe 711573655 708341760 1 49 48 :=
  scan_sound 711573655 708341760 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_145 : safe 711573655 708341760 1 145 48 :=
  scan_sound 711573655 708341760 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(9400298909,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(27426163309,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_241 : safe 711573655 708341760 1 241 48 :=
  scan_sound 711573655 708341760 1 241 [(32055257075,0),(3,0),(5,0),(13,0),(3,0),(32705070553,0),(11,0),(3,0),(7843576003,0),(7,0),(3,0),(25569791077,0),(5,0),(3,0),(32488397839,0),(18123616781,0),(3,0),(5,0),(37534953335,0),(3,0),(235,0),(15825306233,0),(3,0),(7,0),(17,0),(3,0),(31205234887,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(34879486769,0),(3,0),(65,0),(1561972955,0),(3,0),(24029544703,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(42543733865,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_337 : safe 711573655 708341760 1 337 48 :=
  scan_sound 711573655 708341760 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(23598191545,0),(38899531679,0),(3,0),(49752079267,1),(5,0),(3,0),(44871773509,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(16809158999,0),(3,0),(13,0),(95,0),(3,0),(36378435517,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(16062764687,0),(3,0),(1340726803,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(52565720929,0),(4428061511,0),(3,0),(5,0),(7,0),(3,0),(8739721261,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_433 : safe 711573655 708341760 1 433 4 :=
  scan_sound 711573655 708341760 1 433 [(61415030195,1),(3,0),(19,0),(15602558549,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 711573655 708341760 1 := block (n:=196) (join (join z_2_1_1_1_11_49 z_2_1_1_1_11_145) (join z_2_1_1_1_11_241 (join z_2_1_1_1_11_337 z_2_1_1_1_11_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_49 : safe 711573655 708341760 2 49 48 :=
  scan_sound 711573655 708341760 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_145 : safe 711573655 708341760 2 145 48 :=
  scan_sound 711573655 708341760 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2415177536771,0),(3,0),(213112653995,0),(2921866255355,0),(3,0),(2986359236243,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_241 : safe 711573655 708341760 2 241 48 :=
  scan_sound 711573655 708341760 2 241 [(2547186546467,0),(3,0),(5,0),(13,0),(3,0),(3291127882811,0),(11,0),(3,0),(4640403297731,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(7141194203939,0),(3,0),(5,0),(95,0),(3,0),(539364105587,0),(7533747103739,0),(3,0),(7,0),(17,0),(3,0),(6713259601019,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(12094580783627,0),(3,0),(95,0),(6917692343987,0),(3,0),(4826103404267,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(12437381901467,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_337 : safe 711573655 708341760 2 337 48 :=
  scan_sound 711573655 708341760 2 337 [(6656030579939,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(17230477137011,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(18109513913147,0),(3,0),(15677338969283,0),(5,0),(3,0),(6347042822459,0),(17,0),(3,0),(5,0),(21989795277707,0),(3,0),(22572387873635,0),(13,0),(3,0),(11,0),(8484881187443,0),(3,0),(7,0),(5,0),(3,0),(65,0),(21906412236155,0),(3,0),(5,0),(7,0),(3,0),(17047152213731,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_433 : safe 711573655 708341760 2 433 4 :=
  scan_sound 711573655 708341760 2 433 [(8239552576163,0),(3,0),(19,0),(20140995778643,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 711573655 708341760 2 := block (n:=196) (join (join z_2_1_1_1_12_49 z_2_1_1_1_12_145) (join z_2_1_1_1_12_241 (join z_2_1_1_1_12_337 z_2_1_1_1_12_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_49 : safe 711573655 708341760 3 49 48 :=
  scan_sound 711573655 708341760 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_145 : safe 711573655 708341760 3 145 48 :=
  scan_sound 711573655 708341760 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(918703852067933,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_241 : safe 711573655 708341760 3 241 48 :=
  scan_sound 711573655 708341760 3 241 [(529460173347155,0),(3,0),(5,0),(13,0),(3,0),(2233095885784513,0),(11,0),(3,0),(2347452271063747,0),(7,0),(3,0),(1902358375469173,0),(5,0),(3,0),(1906353543605239,0),(1095108088501421,0),(3,0),(5,0),(487014791498927,0),(3,0),(3055,0),(3014191425065633,0),(3,0),(7,0),(17,0),(3,0),(2184809635030303,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(848110726923083,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(5048734768738289,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_337 : safe 711573655 708341760 3 337 48 :=
  scan_sound 711573655 708341760 3 337 [(34645,0),(3,0),(11,0),(7,0),(3,0),(2362134225239137,0),(5229461837603879,0),(3,0),(1838485616230243,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(6609081441274703,0),(3,0),(13,0),(95,0),(3,0),(1619441869510333,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(8490201782062967,0),(3,0),(205,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(205,0),(65,0),(3,0),(5,0),(7,0),(3,0),(8193375872505613,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_433 : safe 711573655 708341760 3 433 4 :=
  scan_sound 711573655 708341760 3 433 [(7481618681156243,0),(3,0),(19,0),(4493203235724869,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 711573655 708341760 3 := block (n:=196) (join (join z_2_1_1_1_13_49 z_2_1_1_1_13_145) (join z_2_1_1_1_13_241 (join z_2_1_1_1_13_337 z_2_1_1_1_13_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_49 : safe 711573655 708341760 4 49 48 :=
  scan_sound 711573655 708341760 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_145 : safe 711573655 708341760 4 145 36 :=
  scan_sound 711573655 708341760 4 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 711573655 708341760 4 := block (n:=84) (join z_2_1_1_1_14_49 z_2_1_1_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_49 : safe 711573655 708341760 5 49 20 :=
  scan_sound 711573655 708341760 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 711573655 708341760 5 := block (n:=20) z_2_1_1_1_15_49 (by decide)
private lemma b_2_1_1_1_16 : barrier 711573655 708341760 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 711573655 708341760 [] := by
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
private lemma z_2_1_1_1_21_49 : safe 33443961785 33306819840 1 49 48 :=
  scan_sound 33443961785 33306819840 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_145 : safe 33443961785 33306819840 1 145 48 :=
  scan_sound 33443961785 33306819840 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_241 : safe 33443961785 33306819840 1 241 48 :=
  scan_sound 33443961785 33306819840 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(882145035383,0),(11,0),(3,0),(1656714893741,0),(7,0),(3,0),(30069832619,0),(5,0),(3,0),(1685627178017,0),(759719937667,0),(3,0),(5,0),(237433116985,0),(3,0),(235,0),(1549748654551,0),(3,0),(7,0),(17,0),(3,0),(1258911378665,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(596684608159,0),(3,0),(65,0),(193013536021,0),(3,0),(1360414412849,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(2003223066343,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_337 : safe 33443961785 33306819840 1 337 48 :=
  scan_sound 33443961785 33306819840 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(2194203363479,0),(241626170257,0),(3,0),(1152721657037,0),(5,0),(3,0),(593384638667,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(2236346667865,0),(3,0),(13,0),(95,0),(3,0),(555366422483,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(1527133616545,0),(3,0),(75836542301,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(2438141870447,0),(2313996438121,0),(3,0),(5,0),(7,0),(3,0),(2414956167779,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_433 : safe 33443961785 33306819840 1 433 28 :=
  scan_sound 33443961785 33306819840 1 433 [(274442029501,0),(3,0),(19,0),(2093082485947,0),(3,0),(2522223955127,0),(5,0),(3,0),(1745591870957,0),(11,0),(3,0),(5,0),(1950820511173,0),(3,0),(132551016545,0),(863404838083,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(2650905772787,0),(13,0),(3,0),(5,0),(1559924554315,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 33443961785 33306819840 1 := block (n:=220) (join (join z_2_1_1_1_21_49 z_2_1_1_1_21_145) (join z_2_1_1_1_21_241 (join z_2_1_1_1_21_337 z_2_1_1_1_21_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_49 : safe 33443961785 33306819840 2 49 48 :=
  scan_sound 33443961785 33306819840 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_145 : safe 33443961785 33306819840 2 145 48 :=
  scan_sound 33443961785 33306819840 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_241 : safe 33443961785 33306819840 2 241 48 :=
  scan_sound 33443961785 33306819840 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(396746894913205,0),(11,0),(3,0),(202265233164205,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(166713662256205,0),(3,0),(5,0),(95,0),(3,0),(9351735022333,0),(15685244158453,0),(3,0),(7,0),(17,0),(3,0),(126881022621301,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(304909345163749,0),(3,0),(95,0),(531934535950525,0),(3,0),(277933312355077,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(14494216789333,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_337 : safe 33443961785 33306819840 2 337 48 :=
  scan_sound 33443961785 33306819840 2 337 [(687459801959053,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(578450544930301,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(3595921524661,0),(3,0),(759918250651309,0),(5,0),(3,0),(786636370879669,0),(17,0),(3,0),(5,0),(898133636783461,0),(3,0),(1053165287730445,0),(13,0),(3,0),(11,0),(255215484144637,0),(3,0),(7,0),(5,0),(3,0),(65,0),(210209630722165,0),(3,0),(5,0),(7,0),(3,0),(860629717074829,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_433 : safe 33443961785 33306819840 2 433 28 :=
  scan_sound 33443961785 33306819840 2 433 [(41112495357133,0),(3,0),(19,0),(665674596032797,0),(3,0),(926125788039733,0),(5,0),(3,0),(567929926216237,0),(11,0),(3,0),(5,0),(881808970805533,0),(3,0),(1275404063246821,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(439151809609837,0),(13,0),(3,0),(5,0),(663466902037501,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 33443961785 33306819840 2 := block (n:=220) (join (join z_2_1_1_1_22_49 z_2_1_1_1_22_145) (join z_2_1_1_1_22_241 (join z_2_1_1_1_22_337 z_2_1_1_1_22_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_49 : safe 33443961785 33306819840 3 49 48 :=
  scan_sound 33443961785 33306819840 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_145 : safe 33443961785 33306819840 3 145 48 :=
  scan_sound 33443961785 33306819840 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_241 : safe 33443961785 33306819840 3 241 38 :=
  scan_sound 33443961785 33306819840 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(14159835335861519,0),(11,0),(3,0),(74847054516918701,0),(7,0),(3,0),(59479294946847899,0),(5,0),(3,0),(75164685373113017,0),(50678521292613091,0),(3,0),(5,0),(132262187460758401,0),(3,0),(3055,0),(1409624237983279,0),(3,0),(7,0),(17,0),(3,0),(61537028166200849,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(53713658026941349,0),(3,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 33443961785 33306819840 3 := block (n:=134) (join z_2_1_1_1_23_49 (join z_2_1_1_1_23_145 z_2_1_1_1_23_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_49 : safe 33443961785 33306819840 4 49 26 :=
  scan_sound 33443961785 33306819840 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 33443961785 33306819840 4 := block (n:=26) z_2_1_1_1_24_49 (by decide)
private lemma b_2_1_1_1_25 : barrier 33443961785 33306819840 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 33443961785 33306819840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 33443961785 33306819840 [] := by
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

private lemma row_2_1_1_1 : certified 15139865 14757120 [47] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 9079690676365 (by decide)) (takeCase (fun _ => quick 631222230711299 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_49 : safe 29174519855 29058877440 1 49 48 :=
  scan_sound 29174519855 29058877440 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_145 : safe 29174519855 29058877440 1 145 48 :=
  scan_sound 29174519855 29058877440 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_241 : safe 29174519855 29058877440 1 241 48 :=
  scan_sound 29174519855 29058877440 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(857555832587,0),(7,0),(3,0),(1471099683293,0),(5,0),(3,0),(1120562254199,0),(880722120517,0),(3,0),(5,0),(747423786655,0),(3,0),(235,0),(33096399313,0),(3,0),(7,0),(17,0),(3,0),(195807326063,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(543081153481,0),(3,0),(65,0),(1303761426787,0),(3,0),(1282433420519,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1823450776129,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_337 : safe 29174519855 29058877440 1 337 48 :=
  scan_sound 29174519855 29058877440 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(1408419375377,0),(1177602333319,0),(3,0),(904885278443,0),(5,0),(3,0),(1184948238269,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(1441407638911,0),(3,0),(13,0),(95,0),(3,0),(407091414389,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(97901393911,0),(3,0),(659000325083,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(971157449849,0),(662454111727,0),(3,0),(5,0),(7,0),(3,0),(503502078053,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_433 : safe 29174519855 29058877440 1 433 36 :=
  scan_sound 29174519855 29058877440 1 433 [(1773324425851,0),(3,0),(19,0),(727539026509,0),(3,0),(1051414522865,0),(5,0),(3,0),(83042428619,0),(11,0),(3,0),(5,0),(866242008883,0),(3,0),(2475912221495,0),(1300175818501,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(2629441410389,0),(13,0),(3,0),(5,0),(1666960464445,0),(3,0),(205,0),(17,0),(3,0),(7,0),(820119602569,0),(3,0),(285846967181,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 29174519855 29058877440 1 := block (n:=228) (join (join z_2_1_1_2_11_49 z_2_1_1_2_11_145) (join z_2_1_1_2_11_241 (join z_2_1_1_2_11_337 z_2_1_1_2_11_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_49 : safe 29174519855 29058877440 2 49 48 :=
  scan_sound 29174519855 29058877440 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_145 : safe 29174519855 29058877440 2 145 48 :=
  scan_sound 29174519855 29058877440 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_241 : safe 29174519855 29058877440 2 241 48 :=
  scan_sound 29174519855 29058877440 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(264677856570379,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(275950188841579,0),(3,0),(5,0),(95,0),(3,0),(262186585607227,0),(166316763976579,0),(3,0),(7,0),(17,0),(3,0),(408514096393219,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(508267148879635,0),(3,0),(95,0),(221765660945275,0),(3,0),(305678172393715,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(323152446578467,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_337 : safe 29174519855 29058877440 2 337 48 :=
  scan_sound 29174519855 29058877440 2 337 [(60202915806763,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(69021874221883,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(279131639753923,0),(3,0),(491761077113611,0),(5,0),(3,0),(278535762078403,0),(17,0),(3,0),(5,0),(758115660541075,0),(3,0),(276879990126763,0),(13,0),(3,0),(11,0),(244476822790459,0),(3,0),(7,0),(5,0),(3,0),(65,0),(5723080129795,0),(3,0),(5,0),(7,0),(3,0),(36198712866859,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_433 : safe 29174519855 29058877440 2 433 36 :=
  scan_sound 29174519855 29058877440 2 433 [(181798365486571,0),(3,0),(19,0),(499461843205147,0),(3,0),(592319573987395,0),(5,0),(3,0),(232713512792971,0),(11,0),(3,0),(5,0),(859431345403675,0),(3,0),(713312135042323,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(729082471903051,0),(13,0),(3,0),(5,0),(1201583410535995,0),(3,0),(666656020070371,0),(17,0),(3,0),(7,0),(183333984826771,0),(3,0),(65,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 29174519855 29058877440 2 := block (n:=228) (join (join z_2_1_1_2_12_49 z_2_1_1_2_12_145) (join z_2_1_1_2_12_241 (join z_2_1_1_2_12_337 z_2_1_1_2_12_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_49 : safe 29174519855 29058877440 3 49 48 :=
  scan_sound 29174519855 29058877440 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_145 : safe 29174519855 29058877440 3 145 48 :=
  scan_sound 29174519855 29058877440 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_241 : safe 29174519855 29058877440 3 241 43 :=
  scan_sound 29174519855 29058877440 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(7986678614067467,0),(7,0),(3,0),(25354420422010733,0),(5,0),(3,0),(66048044079632159,0),(109095058345783525,0),(3,0),(5,0),(44354417453375767,0),(3,0),(3055,0),(110137843634302393,0),(3,0),(7,0),(17,0),(3,0),(83149782822962183,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(42214632576304723,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 29174519855 29058877440 3 := block (n:=139) (join z_2_1_1_2_13_49 (join z_2_1_1_2_13_145 z_2_1_1_2_13_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_49 : safe 29174519855 29058877440 4 49 27 :=
  scan_sound 29174519855 29058877440 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 29174519855 29058877440 4 := block (n:=27) z_2_1_1_2_14_49 (by decide)
private lemma b_2_1_1_2_15 : barrier 29174519855 29058877440 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 29174519855 29058877440 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 29174519855 29058877440 [] := by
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

private lemma row_2_1_1_2 : certified 620734465 605393280 [47] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 118010458853 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 275356126722629 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 25450113065 24821475840 [47] := branch (takeCase (fun _ => quick 148104949523 (by decide)) (takeCase (fun _ => quick 10169605179997 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 14451051225689149 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_4 : certified 1043454635665 1017680860800 [47] := branch (takeCase (fun _ => quick 8640086336731 (by decide)) (takeCase (fun _ => quick 446846126707733 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_5 : certified 42781640062265 41724915644160 [47] := branch (takeCase (fun _ => quick 395318320055651 (by decide)) (takeCase (fun _ => quick 22260149023501 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6 : certified 1754047242552865 1710721541761920 [47] := branch (takeCase (fun _ => quick 11295070478275243 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [41, 47] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_49 : safe 16366194065 16321374720 1 49 48 :=
  scan_sound 16366194065 16321374720 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_145 : safe 16366194065 16321374720 1 145 48 :=
  scan_sound 16366194065 16321374720 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_241 : safe 16366194065 16321374720 1 241 48 :=
  scan_sound 16366194065 16321374720 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_337 : safe 16366194065 16321374720 1 337 48 :=
  scan_sound 16366194065 16321374720 1 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(196733104321,0),(3,0),(13,0),(95,0),(3,0),(472068427595,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(1267806299209,0),(3,0),(1030535406437,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(1000754771783,0),(1352698227793,0),(3,0),(5,0),(7,0),(3,0),(215912986715,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_433 : safe 16366194065 16321374720 1 433 48 :=
  scan_sound 16366194065 16321374720 1 433 [(1282808545477,0),(3,0),(19,0),(687030740083,0),(3,0),(580644272591,0),(5,0),(3,0),(781217094773,0),(11,0),(3,0),(5,0),(49686747661,0),(3,0),(716867120393,0),(62466572731,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(1200463808363,0),(13,0),(3,0),(5,0),(1508538534019,0),(3,0),(205,0),(17,0),(3,0),(7,0),(671538989623,0),(3,0),(1163432807219,0),(5,0),(3,0),(82896984473,0),(7,0),(3,0),(5,0),(11,0),(3,0),(1366272412877,0),(1173292558783,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_529 : safe 16366194065 16321374720 1 529 48 :=
  scan_sound 16366194065 16321374720 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(71537506297,0),(3,0),(5,0),(1567664566471,0),(3,0),(19,0),(7,0),(3,0),(203675329577,0),(13,0),(3,0),(235,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(963318468085,0),(3,0),(7,0),(11,0),(3,0),(1800390367871,0),(19,0),(3,0),(1788548358053,0),(5,0),(3,0),(1417731651923,0),(999955324477,0),(3,0),(5,0),(95,0),(3,0),(13,0),(1216441204369,0),(3,0),(1328534336237,0),(1599316308703,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_625 : safe 16366194065 16321374720 1 625 48 :=
  scan_sound 16366194065 16321374720 1 625 [(5,0),(3,0),(17,0),(1313263683763,0),(3,0),(5,0),(7,0),(3,0),(181873420469,0),(115,0),(3,0),(166715994467,0),(11,0),(3,0),(840574131017,0),(5,0),(3,0),(317096163863,0),(2051891464225,0),(3,0),(5,0),(23,0),(3,0),(11,0),(209496449557,0),(3,0),(784015039313,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(1929333727351,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(1155093696433,0),(3,0),(23,0),(5,0),(3,0),(758347672763,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_721 : safe 16366194065 16321374720 1 721 5 :=
  scan_sound 16366194065 16321374720 1 721 [(7,0),(3,0),(5,0),(65,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 16366194065 16321374720 1 := block (n:=341) (join (join (join z_2_1_2_1_11_49 z_2_1_2_1_11_145) (join z_2_1_2_1_11_241 z_2_1_2_1_11_337)) (join (join z_2_1_2_1_11_433 z_2_1_2_1_11_529) (join z_2_1_2_1_11_625 z_2_1_2_1_11_721))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_49 : safe 16366194065 16321374720 2 49 48 :=
  scan_sound 16366194065 16321374720 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_145 : safe 16366194065 16321374720 2 145 48 :=
  scan_sound 16366194065 16321374720 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_241 : safe 16366194065 16321374720 2 241 48 :=
  scan_sound 16366194065 16321374720 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_337 : safe 16366194065 16321374720 2 337 48 :=
  scan_sound 16366194065 16321374720 2 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(454795926866557,0),(3,0),(23064783928885,0),(5,0),(3,0),(462134260682365,0),(17,0),(3,0),(5,0),(223139367371437,0),(3,0),(34906476909205,0),(13,0),(3,0),(11,0),(56102019040261,0),(3,0),(7,0),(5,0),(3,0),(65,0),(575695340081725,0),(3,0),(5,0),(7,0),(3,0),(228726314984725,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_433 : safe 16366194065 16321374720 2 433 48 :=
  scan_sound 16366194065 16321374720 2 433 [(262437912553813,0),(3,0),(19,0),(307192910216485,0),(3,0),(206397296389885,0),(5,0),(3,0),(174701750892469,0),(11,0),(3,0),(5,0),(222092654513701,0),(3,0),(263948532800557,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(664108237690357,0),(13,0),(3,0),(5,0),(279669840036613,0),(3,0),(775343027578717,0),(17,0),(3,0),(7,0),(646046324373421,0),(3,0),(65,0),(5,0),(3,0),(197215630390477,0),(7,0),(3,0),(5,0),(11,0),(3,0),(832913726441893,0),(65,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_529 : safe 16366194065 16321374720 2 529 48 :=
  scan_sound 16366194065 16321374720 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(951014398680205,0),(3,0),(5,0),(971713227849997,0),(3,0),(19,0),(7,0),(3,0),(276465705817453,0),(13,0),(3,0),(767286973803565,0),(5,0),(3,0),(525803666803141,0),(1002759315096061,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(848546906723869,0),(19,0),(3,0),(678898838085397,0),(5,0),(3,0),(214784350311781,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(461749767631549,0),(3,0),(916807519714789,0),(95,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_625 : safe 16366194065 16321374720 2 625 48 :=
  scan_sound 16366194065 16321374720 2 625 [(5,0),(3,0),(17,0),(189641199788197,0),(3,0),(5,0),(7,0),(3,0),(585948625737781,0),(218356570115533,0),(3,0),(1063829626336069,0),(11,0),(3,0),(16055,0),(5,0),(3,0),(65,0),(107426115985501,0),(3,0),(5,0),(23,0),(3,0),(11,0),(991078380531445,0),(3,0),(1108597276004413,0),(7,0),(3,0),(1297694564544733,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(170163902436685,0),(19,0),(3,0),(7,0),(852742445378557,0),(3,0),(23,0),(5,0),(3,0),(315389533988437,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_721 : safe 16366194065 16321374720 2 721 5 :=
  scan_sound 16366194065 16321374720 2 721 [(7,0),(3,0),(5,0),(857812629126757,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 16366194065 16321374720 2 := block (n:=341) (join (join (join z_2_1_2_1_12_49 z_2_1_2_1_12_145) (join z_2_1_2_1_12_241 z_2_1_2_1_12_337)) (join (join z_2_1_2_1_12_433 z_2_1_2_1_12_529) (join z_2_1_2_1_12_625 z_2_1_2_1_12_721))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_49 : safe 16366194065 16321374720 3 49 48 :=
  scan_sound 16366194065 16321374720 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_145 : safe 16366194065 16321374720 3 145 48 :=
  scan_sound 16366194065 16321374720 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_241 : safe 16366194065 16321374720 3 241 48 :=
  scan_sound 16366194065 16321374720 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_337 : safe 16366194065 16321374720 3 337 21 :=
  scan_sound 16366194065 16321374720 3 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(71653556005378441,0),(3,0),(13,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 16366194065 16321374720 3 := block (n:=165) (join (join z_2_1_2_1_13_49 z_2_1_2_1_13_145) (join z_2_1_2_1_13_241 z_2_1_2_1_13_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_49 : safe 16366194065 16321374720 4 49 34 :=
  scan_sound 16366194065 16321374720 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 16366194065 16321374720 4 := block (n:=34) z_2_1_2_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_15_49 : safe 16366194065 16321374720 5 49 2 :=
  scan_sound 16366194065 16321374720 5 49 [(7,0),(3,0)] (by decide)
private lemma b_2_1_2_1_15 : barrier 16366194065 16321374720 5 := block (n:=2) z_2_1_2_1_15_49 (by decide)
private lemma b_2_1_2_1_16 : barrier 16366194065 16321374720 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 16366194065 16321374720 [] := by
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

private lemma row_2_1_2_1 : certified 348216895 340028640 [47] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 138618891035 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 275369771983835 (by decide)) (takeCase (fun _ => quick 4620633309454069 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_2_2 : certified 14276892695 13949270160 [47] := branch (takeCase (fun _ => quick 4532527661 (by decide)) (takeCase (fun _ => quick 2349747117667 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3018288569923315 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_3 : certified 585352600495 571928172480 [47] := branch (takeCase (fun _ => quick 5301831417445 (by decide)) (takeCase (fun _ => quick 219212403458603 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 23999456620295 23449063167600 [47] := branch (takeCase (fun _ => quick 214230227076317 (by decide)) (takeCase (fun _ => quick 9591532945327891 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 983977721432095 961411597967520 [47] := branch (takeCase (fun _ => quick 6290438113806997 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [41, 47] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8008988585 7821273600 [47] := branch (takeCase (fun _ => quick 33702874259 (by decide)) (takeCase (fun _ => quick 2577144452317 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 50866300102333 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 328368531985 320858438400 [47] := branch (takeCase (fun _ => quick 396998143579 (by decide)) (takeCase (fun _ => quick 128010483364757 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 13463109811385 13155382195200 [47] := branch (takeCase (fun _ => quick 21480719473379 (by decide)) (takeCase (fun _ => quick 5190395263465357 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 551987502266785 539370856224000 [47] := branch (takeCase (fun _ => quick 1485588762571819 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [41, 47] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 184206737455 179889907680 [47] := branch (takeCase (fun _ => quick 1623069823717 (by decide)) (takeCase (fun _ => quick 70107393609131 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 7552476235655 7379769307920 [47] := branch (takeCase (fun _ => quick 17929795086173 (by decide)) (takeCase (fun _ => quick 2451312783619843 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 309651525661855 302574824717760 [47] := branch (takeCase (fun _ => quick 2844027659789077 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [41, 47] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4236754961465 4137468491520 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 173706953420065 169734719306880 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [41, 47] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 97445364113695 95161775919840 [47] := branch (takeCase (fun _ => quick 95824560695701 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [41, 47] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7_1 : certified 2241243374614985 2188720846771200 [47] := branch (takeCase (fun _ => quick 2052367174477619 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [41, 47] := branch (takeCase row_2_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [41, 47] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 41, 47] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_49 : safe 13519899445 13493910528 1 49 48 :=
  scan_sound 13519899445 13493910528 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_145 : safe 13519899445 13493910528 1 145 48 :=
  scan_sound 13519899445 13493910528 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_241 : safe 13519899445 13493910528 1 241 48 :=
  scan_sound 13519899445 13493910528 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_337 : safe 13519899445 13493910528 1 337 48 :=
  scan_sound 13519899445 13493910528 1 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_433 : safe 13519899445 13493910528 1 433 48 :=
  scan_sound 13519899445 13493910528 1 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(2106533502793,0),(1718377944659,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_529 : safe 13519899445 13493910528 1 529 48 :=
  scan_sound 13519899445 13493910528 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(4109014891781,0),(3,0),(5,0),(7331245941947,0),(3,0),(19,0),(7,0),(3,0),(6962937207157,0),(13,0),(3,0),(47,0),(5,0),(3,0),(95,0),(13,0),(3,0),(5,0),(4855405462865,0),(3,0),(7,0),(11,0),(3,0),(6995897831443,0),(19,0),(3,0),(6108924863809,0),(5,0),(3,0),(1539190595671,0),(4749211591673,0),(3,0),(5,0),(19,0),(3,0),(13,0),(1025785426877,0),(3,0),(736747315945,0),(344286040307,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_625 : safe 13519899445 13493910528 1 625 48 :=
  scan_sound 13519899445 13493910528 1 625 [(5,0),(3,0),(17,0),(6470346701879,0),(3,0),(5,0),(7,0),(3,0),(4143225788689,0),(23,0),(3,0),(7910086061863,0),(11,0),(3,0),(8163862910485,0),(5,0),(3,0),(815721765835,0),(6619228080653,0),(3,0),(5,0),(23,0),(3,0),(11,0),(834883611377,0),(3,0),(4036398902653,0),(7,0),(3,0),(19,0),(5,0),(3,0),(13,0),(126723177131,0),(3,0),(5,0),(17,0),(3,0),(13,0),(19,0),(3,0),(7,0),(704105712221,0),(3,0),(23,0),(5,0),(3,0),(534600516511,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_721 : safe 13519899445 13493910528 1 721 48 :=
  scan_sound 13519899445 13493910528 1 721 [(7,0),(3,0),(5,0),(13,0),(3,0),(17,0),(2562172855877,0),(3,0),(11,0),(1470877814267,0),(3,0),(5027313034951,0),(5,0),(3,0),(7,0),(47,0),(3,0),(5,0),(2238229349549,0),(3,0),(2454814976857,0),(7,0),(3,0),(13,0),(1781499345041,0),(3,0),(1542657305629,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(5489351546699,0),(3,0),(7,0),(13,0),(3,0),(19,0),(17,0),(3,0),(11,0),(5,0),(3,0),(19369789993,0),(125742554675,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_817 : safe 13519899445 13493910528 1 817 48 :=
  scan_sound 13519899445 13493910528 1 817 [(19,0),(3,0),(6077934681709,0),(8972635233143,0),(3,0),(23,0),(1071460060901,0),(3,0),(7,0),(5,0),(3,0),(1078053705319,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(210797289293,0),(3,0),(13,0),(1008591682691,0),(3,0),(2228657334031,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(11412359837237,0),(3,0),(1950433360417,0),(13,0),(3,0),(651317386039,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(9436472787155,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_913 : safe 13519899445 13493910528 1 913 48 :=
  scan_sound 13519899445 13493910528 1 913 [(11,0),(3,0),(7,0),(115,0),(3,0),(13,0),(5,0),(3,0),(835478977009,0),(7,0),(3,0),(5,0),(4088745277865,0),(3,0),(6820767046645,0),(23,0),(3,0),(11538152386987,0),(13,0),(3,0),(2197613970073,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(9336017733095,0),(3,0),(2519585147539,0),(7,0),(3,0),(4549164301249,0),(11,0),(3,0),(41,0),(5,0),(3,0),(23,0),(10728969813647,0),(3,0),(5,0),(10074568169021,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_1009 : safe 13519899445 13493910528 1 1009 16 :=
  scan_sound 13519899445 13493910528 1 1009 [(2168404238753,0),(3,0),(169,0),(5,0),(3,0),(84820634851,0),(2135570286629,0),(3,0),(5,0),(13,0),(3,0),(13329801493927,0),(47,0),(3,0),(17,0),(65,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 13519899445 13493910528 1 := block (n:=496) (join (join (join z_2_2_1_1_11_49 z_2_2_1_1_11_145) (join z_2_2_1_1_11_241 (join z_2_2_1_1_11_337 z_2_2_1_1_11_433))) (join (join z_2_2_1_1_11_529 (join z_2_2_1_1_11_625 z_2_2_1_1_11_721)) (join z_2_2_1_1_11_817 (join z_2_2_1_1_11_913 z_2_2_1_1_11_1009)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_49 : safe 13519899445 13493910528 2 49 48 :=
  scan_sound 13519899445 13493910528 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_145 : safe 13519899445 13493910528 2 145 48 :=
  scan_sound 13519899445 13493910528 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_241 : safe 13519899445 13493910528 2 241 48 :=
  scan_sound 13519899445 13493910528 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_337 : safe 13519899445 13493910528 2 337 48 :=
  scan_sound 13519899445 13493910528 2 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_433 : safe 13519899445 13493910528 2 433 48 :=
  scan_sound 13519899445 13493910528 2 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(1843218219833153,0),(13,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_529 : safe 13519899445 13493910528 2 529 48 :=
  scan_sound 13519899445 13493910528 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(709132223241737,0),(3,0),(5,0),(1381630282002569,0),(3,0),(19,0),(7,0),(3,0),(327620107414889,0),(13,0),(3,0),(2370294130634537,0),(5,0),(3,0),(2653752934848737,0),(798444719152313,0),(3,0),(5,0),(19,0),(3,0),(7,0),(11,0),(3,0),(1704573339359321,0),(19,0),(3,0),(3427874764648433,0),(5,0),(3,0),(3982322876500481,0),(13,0),(3,0),(5,0),(13,0),(3,0),(13,0),(4395539985475193,0),(3,0),(1716942574890113,0),(19,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_625 : safe 13519899445 13493910528 2 625 48 :=
  scan_sound 13519899445 13493910528 2 625 [(5,0),(3,0),(17,0),(1701815865925697,0),(3,0),(5,0),(7,0),(3,0),(3486984155918993,0),(1186095341936201,0),(3,0),(4961845093533281,0),(11,0),(3,0),(61009,0),(5,0),(3,0),(13,0),(4993396818729881,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1829655225864785,0),(3,0),(5876604834269177,0),(7,0),(3,0),(4849740707387417,0),(5,0),(3,0),(13,0),(19,0),(3,0),(5,0),(17,0),(3,0),(5899719701601737,0),(19,0),(3,0),(7,0),(3070362609996473,0),(3,0),(23,0),(5,0),(3,0),(2310796399687217,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_721 : safe 13519899445 13493910528 2 721 48 :=
  scan_sound 13519899445 13493910528 2 721 [(7,0),(3,0),(5,0),(3907501241261825,0),(3,0),(17,0),(19,0),(3,0),(11,0),(2502593866594313,0),(3,0),(2788164925551905,0),(5,0),(3,0),(7,0),(5498655584325233,0),(3,0),(5,0),(13,0),(3,0),(2588821220274017,0),(7,0),(3,0),(13,0),(248348229249425,0),(3,0),(4946358450099257,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(6972416352884201,0),(3,0),(7,0),(13,0),(3,0),(7116892168229897,0),(17,0),(3,0),(11,0),(5,0),(3,0),(247,0),(2171836419090713,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_817 : safe 13519899445 13493910528 2 817 48 :=
  scan_sound 13519899445 13493910528 2 817 [(19,0),(3,0),(1213761168116057,0),(2705218945871297,0),(3,0),(8749900677748409,0),(1338769919372489,0),(3,0),(7,0),(5,0),(3,0),(7877744160340961,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(718094641782809,0),(3,0),(8953112880417953,0),(8092664658739193,0),(3,0),(205935293160017,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(9528844991170793,0),(3,0),(19,0),(6929324834754473,0),(3,0),(13,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(2756383850294489,0),(3,0),(7438099474953137,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_913 : safe 13519899445 13493910528 2 913 48 :=
  scan_sound 13519899445 13493910528 2 913 [(11,0),(3,0),(7,0),(247,0),(3,0),(13,0),(5,0),(3,0),(4913225478262865,0),(7,0),(3,0),(5,0),(1206990391141889,0),(3,0),(3339366337862249,0),(23,0),(3,0),(5547159684847145,0),(13,0),(3,0),(873030295699937,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(10061971008235745,0),(3,0),(13,0),(7,0),(3,0),(1733111891234033,0),(11,0),(3,0),(4579286134272257,0),(5,0),(3,0),(23,0),(169,0),(3,0),(5,0),(13,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_1009 : safe 13519899445 13493910528 2 1009 16 :=
  scan_sound 13519899445 13493910528 2 1009 [(106817189851313,0),(3,0),(740898313482713,0),(5,0),(3,0),(9416565525169721,0),(3857657846363465,0),(3,0),(5,0),(13,0),(3,0),(6242814322683233,0),(19,0),(3,0),(17,0),(8728358514219185,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 13519899445 13493910528 2 := block (n:=496) (join (join (join z_2_2_1_1_12_49 z_2_2_1_1_12_145) (join z_2_2_1_1_12_241 (join z_2_2_1_1_12_337 z_2_2_1_1_12_433))) (join (join z_2_2_1_1_12_529 (join z_2_2_1_1_12_625 z_2_2_1_1_12_721)) (join z_2_2_1_1_12_817 (join z_2_2_1_1_12_913 z_2_2_1_1_12_1009)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_49 : safe 13519899445 13493910528 3 49 48 :=
  scan_sound 13519899445 13493910528 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_145 : safe 13519899445 13493910528 3 145 48 :=
  scan_sound 13519899445 13493910528 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_241 : safe 13519899445 13493910528 3 241 48 :=
  scan_sound 13519899445 13493910528 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_337 : safe 13519899445 13493910528 3 337 30 :=
  scan_sound 13519899445 13493910528 3 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 13519899445 13493910528 3 := block (n:=174) (join (join z_2_2_1_1_13_49 z_2_2_1_1_13_145) (join z_2_2_1_1_13_241 z_2_2_1_1_13_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_49 : safe 13519899445 13493910528 4 49 36 :=
  scan_sound 13519899445 13493910528 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 13519899445 13493910528 4 := block (n:=36) z_2_2_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_15_49 : safe 13519899445 13493910528 5 49 3 :=
  scan_sound 13519899445 13493910528 5 49 [(7,0),(3,0),(0,0)] (by decide)
private lemma b_2_2_1_1_15 : barrier 13519899445 13493910528 5 := block (n:=3) z_2_2_1_1_15_49 (by decide)
private lemma b_2_2_1_1_16 : barrier 13519899445 13493910528 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 13519899445 13493910528 [] := by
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

private lemma row_2_2_1_1 : certified 287657435 281123136 [47] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 585042775231 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 78312984493663 (by decide)) (takeCase (fun _ => quick 55088974700464721 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_2 : certified 11793954835 11532741984 [47] := branch (takeCase (fun _ => quick 159243892009 (by decide)) (takeCase (fun _ => quick 21418708522247 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 32811206850881255 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 483552148235 472849114752 [47] := branch (takeCase (fun _ => quick 21600911305985 (by decide)) (takeCase (fun _ => quick 534366608129359 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 19825638077635 19386820398240 [47] := branch (takeCase (fun _ => quick 176592802287385 (by decide)) (takeCase (fun _ => quick 8605483261594583 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 812851161183035 794859643021248 [47] := branch (takeCase (fun _ => quick 13745229006831473 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [41, 47] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6616121005 6477545592 [47] := branch (takeCase (fun _ => quick 246352703767 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 271260961205 265733596548 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 11121699409405 10895231685744 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 455989675785605 446704653342780 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [41, 47] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 152170783115 148995262080 [47] := branch (takeCase (fun _ => quick 546727248257 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6239002107715 6112353251520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 255799086416315 250610030818560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [41, 47] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3499928011645 3426902741304 [47] := branch (takeCase (fun _ => quick 51484705296679 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 143497048477445 140584605315876 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [41, 47] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 80498344267835 78818774763456 [47] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [41, 47] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_6_1 : certified 1851461918160205 1812831831272952 [47] := branch (takeCase (fun _ => quick 62992122027821239 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [41, 47] := branch (takeCase row_2_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [41, 47] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 41, 47] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5465491265 5342077440 [47] := branch (takeCase (fun _ => quick 31499428427 (by decide)) (takeCase (fun _ => quick 1938571305637 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1104268682549125 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 224085141865 219152367360 [47] := branch (takeCase (fun _ => quick 200781614419 (by decide)) (takeCase (fun _ => quick 75109187088413 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 9187490816465 8985374254080 [47] := branch (takeCase (fun _ => quick 73372087779611 (by decide)) (takeCase (fun _ => quick 912831000154837 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 376687123475065 368400471609600 [47] := branch (takeCase (fun _ => quick 2054023028506531 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [41, 47] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 125706299095 123090367680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5153958262895 5049635797920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 211312288778695 207037998437760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [41, 47] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2891244879185 2831301043200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 118541040046585 116150754700800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [41, 47] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 66498632221255 65120146580160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_2 : certified 2726443921071455 2671476489467040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [41, 47] := branch (takeCase row_2_3_4_1 (takeCase row_2_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_5_1 : certified 1529468541088865 1497763593930240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [41, 47] := branch (takeCase row_2_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [41, 47] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 41, 47] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 103844334035 101500209216 [47] := branch (takeCase (fun _ => quick 612276422633 (by decide)) (takeCase (fun _ => quick 42107539456615 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4257617695435 4163925249504 [47] := branch (takeCase (fun _ => quick 34984761749953 (by decide)) (takeCase (fun _ => quick 1298648716318799 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 174562325512835 170723351901312 [47] := branch (takeCase (fun _ => quick 4263183048154073 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [41, 47] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2388419682805 2338733987352 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 97925206995005 95943777623988 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [41, 47] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 54933652704515 53795110884480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_2 : certified 2252279760885115 2206880382237120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [41, 47] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4_1 : certified 1263474012203845 1237291779518424 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [41, 47] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [41, 47] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 41, 47] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1973042346665 1928504712960 [47] := branch (takeCase (fun _ => quick 4316251806611 (by decide)) (takeCase (fun _ => quick 366540556219357 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 80894736213265 79114610010240 [47] := branch (takeCase (fun _ => quick 296592379489627 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [41, 47] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_5_2_1 : certified 45379973973295 44435962761120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_2 : certified 1860578932905095 1822932472319280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [41, 47] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 1043739401385785 1022107497868800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [41, 47] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [41, 47] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 41, 47] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 37487804586635 36641590284096 [47] := branch (takeCase (fun _ => quick 1630663496411777 (by decide)) (takeCase (fun _ => quick 10455719166466447 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2 : certified 1536999988052035 1503177620464224 [47] := branch (takeCase (fun _ => quick 6053589244658329 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [41, 47] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 862219505492605 844283309462712 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [41, 47] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [41, 47] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 41, 47] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 712268287146065 696190216135680 [47] := branch (takeCase (fun _ => quick 12351856130459 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [41, 47] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [41, 47] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 41, 47] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [41, 47] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 41, 47] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [41, 47] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 41, 47] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10_1 : certified 119157272720362435 113694492684660768 [41, 47] := branch (capEnd (by decide))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 41, 47] := branch (takeCase row_2_10_1 (capEnd (by decide)))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 41, 47] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_49 : safe 9250457515 9212313600 1 49 48 :=
  scan_sound 9250457515 9212313600 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_145 : safe 9250457515 9212313600 1 145 48 :=
  scan_sound 9250457515 9212313600 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_241 : safe 9250457515 9212313600 1 241 48 :=
  scan_sound 9250457515 9212313600 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(40797314557,0),(11,0),(3,0),(405899892751,0),(7,0),(3,0),(304754872249,0),(5,0),(3,0),(285382044043,0),(376527632897,0),(3,0),(5,0),(446207535251,0),(3,0),(235,0),(404806944029,0),(3,0),(7,0),(17,0),(3,0),(393606927139,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(373304834741,0),(3,0),(65,0),(313264853639,0),(3,0),(338733266491,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(293245737677,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_337 : safe 9250457515 9212313600 1 337 48 :=
  scan_sound 9250457515 9212313600 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(43655465821,0),(6577153883,0),(3,0),(300430233199,0),(5,0),(3,0),(85429951513,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(419507753459,0),(3,0),(13,0),(95,0),(3,0),(175673033329,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(626650099211,0),(3,0),(14729809567,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(693741507493,0),(317856972707,0),(3,0),(5,0),(7,0),(3,0),(183194003617,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_433 : safe 9250457515 9212313600 1 433 26 :=
  scan_sound 9250457515 9212313600 1 433 [(548414973119,0),(3,0),(19,0),(143056725353,0),(3,0),(56803778749,0),(5,0),(3,0),(81231871183,0),(11,0),(3,0),(5,0),(277868563991,0),(3,0),(275681370187,0),(310607566529,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(730545496273,0),(13,0),(3,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 9250457515 9212313600 1 := block (n:=218) (join (join z_3_1_1_1_11_49 z_3_1_1_1_11_145) (join z_3_1_1_1_11_241 (join z_3_1_1_1_11_337 z_3_1_1_1_11_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_49 : safe 9250457515 9212313600 2 49 48 :=
  scan_sound 9250457515 9212313600 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_145 : safe 9250457515 9212313600 2 145 48 :=
  scan_sound 9250457515 9212313600 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_241 : safe 9250457515 9212313600 2 241 48 :=
  scan_sound 9250457515 9212313600 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(88318304721767,0),(11,0),(3,0),(80852119816463,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(34550971577327,0),(3,0),(5,0),(95,0),(3,0),(113398522827647,0),(1034205638183,0),(3,0),(7,0),(17,0),(3,0),(31372006573223,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(21054923449463,0),(3,0),(95,0),(76125697520063,0),(3,0),(172021315919063,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(6434114493767,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_337 : safe 9250457515 9212313600 2 337 48 :=
  scan_sound 9250457515 9212313600 2 337 [(78110772487343,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(94757797987967,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(40509927315047,0),(3,0),(62670500369423,0),(5,0),(3,0),(97363247740007,0),(17,0),(3,0),(5,0),(49481072602103,0),(3,0),(194572384154927,0),(13,0),(3,0),(11,0),(21693020093567,0),(3,0),(7,0),(5,0),(3,0),(65,0),(177023299611047,0),(3,0),(5,0),(7,0),(3,0),(80311233306287,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_433 : safe 9250457515 9212313600 2 433 26 :=
  scan_sound 9250457515 9212313600 2 433 [(13984350140783,0),(3,0),(19,0),(46605181145567,0),(3,0),(190144747250663,0),(5,0),(3,0),(340924501000847,0),(11,0),(3,0),(5,0),(117695449415903,0),(3,0),(25077067166327,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(207377593324367,0),(13,0),(3,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 9250457515 9212313600 2 := block (n:=218) (join (join z_3_1_1_1_12_49 z_3_1_1_1_12_145) (join z_3_1_1_1_12_241 (join z_3_1_1_1_12_337 z_3_1_1_1_12_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_49 : safe 9250457515 9212313600 3 49 48 :=
  scan_sound 9250457515 9212313600 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_145 : safe 9250457515 9212313600 3 145 48 :=
  scan_sound 9250457515 9212313600 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_241 : safe 9250457515 9212313600 3 241 48 :=
  scan_sound 9250457515 9212313600 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(23158222506572677,0),(11,0),(3,0),(3675467753634319,0),(7,0),(3,0),(26854629214769161,0),(5,0),(3,0),(28125610413414163,0),(6264080790036257,0),(3,0),(5,0),(17542745292182699,0),(3,0),(3055,0),(12842140435309541,0),(3,0),(7,0),(17,0),(3,0),(13671233451623131,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(12948973988438711,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(3620170028864117,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_337 : safe 9250457515 9212313600 3 337 48 :=
  scan_sound 9250457515 9212313600 3 337 [(34645,0),(3,0),(11,0),(7,0),(3,0),(14010573512049829,0),(47831649564308483,0),(3,0),(3984497182241071,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(71721280318703051,0),(3,0),(13,0),(95,0),(3,0),(64343862999504241,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(95246396652972179,0),(3,0),(205,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(205,0),(65,0),(3,0),(5,0),(7,0),(3,0),(88550656470479617,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_433 : safe 9250457515 9212313600 3 433 2 :=
  scan_sound 9250457515 9212313600 3 433 [(129206415104431391,0),(3,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 9250457515 9212313600 3 := block (n:=194) (join (join z_3_1_1_1_13_49 z_3_1_1_1_13_145) (join z_3_1_1_1_13_241 (join z_3_1_1_1_13_337 z_3_1_1_1_13_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_49 : safe 9250457515 9212313600 4 49 41 :=
  scan_sound 9250457515 9212313600 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 9250457515 9212313600 4 := block (n:=41) z_3_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_15_49 : safe 9250457515 9212313600 5 49 5 :=
  scan_sound 9250457515 9212313600 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_15 : barrier 9250457515 9212313600 5 := block (n:=5) z_3_1_1_1_15_49 (by decide)
private lemma b_3_1_1_1_16 : barrier 9250457515 9212313600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 9250457515 9212313600 [] := by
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

private lemma row_3_1_1_1 : certified 196818245 191923200 [47] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 53070976801 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 154616224990849 (by decide)) (takeCase (fun _ => quick 8397290428069967 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 8069548045 7873420800 [47] := branch (takeCase (fun _ => quick 66144171127 (by decide)) (takeCase (fun _ => quick 1828610515001 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5608483896237209 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 330851469845 322814822400 [47] := branch (takeCase (fun _ => quick 1932606219167 (by decide)) (takeCase (fun _ => quick 38120905203601 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 13564910263645 13235412288000 [47] := branch (takeCase (fun _ => quick 24717310254727 (by decide)) (takeCase (fun _ => quick 677390516716841 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 556161320809445 542651908377600 [47] := branch (takeCase (fun _ => quick 3819641793888047 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [41, 47] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4526819635 4422230400 [47] := branch (takeCase (fun _ => quick 12978443209 (by decide)) (takeCase (fun _ => quick 1649297626247 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1071428359151783 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 185599605035 181416737600 [47] := branch (takeCase (fun _ => quick 123510333089 (by decide)) (takeCase (fun _ => quick 36727551458607 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 7609583806435 7438191532800 [47] := branch (takeCase (fun _ => quick 41112386741689 (by decide)) (takeCase (fun _ => quick 2793013573651607 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 311992936063835 304965958136000 [47] := branch (takeCase (fun _ => quick 1276968410226449 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [41, 47] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 104116851605 101719296000 [47] := branch (takeCase (fun _ => quick 275344897823 (by decide)) (takeCase (fun _ => quick 8182358408209 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4268790915805 4172913024000 [47] := branch (takeCase (fun _ => quick 10960926967303 (by decide)) (takeCase (fun _ => quick 1577771905051049 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 175020427548005 171091855872000 [47] := branch (takeCase (fun _ => quick 809621763332783 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [41, 47] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2394687586915 2339551804800 [47] := branch (takeCase (fun _ => quick 2433975545401 (by decide)) (takeCase (fun _ => quick 829089390938903 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 98182191063515 95977327611200 [47] := branch (takeCase (fun _ => quick 492594527931281 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [41, 47] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 55077814499045 53809699507200 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_2 : certified 2258190394460845 2207478863116800 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [41, 47] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6_1 : certified 1266789733478035 1237623096662400 [47] := branch (takeCase (fun _ => quick 9431674997479849 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [41, 47] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [41, 47] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 41, 47] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3739546655 3656136960 [47] := branch (takeCase (fun _ => quick 11466618005 (by decide)) (takeCase (fun _ => quick 396522542971 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3132109550819995 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 153321412855 149988666240 [47] := branch (takeCase (fun _ => quick 1275295653517 (by decide)) (takeCase (fun _ => quick 43979557405187 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 6286177927055 6149622366720 [47] := branch (takeCase (fun _ => quick 31361064687557 (by decide)) (takeCase (fun _ => quick 823015694457931 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 257733295009255 252134604086400 [47] := branch (takeCase (fun _ => quick 2175363665505853 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [41, 47] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 86009573065 84243489120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3526392495665 3455988851280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 144582092322265 141697548699840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [41, 47] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1978220180495 1937752588800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 81107027400295 79493993107200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [41, 47] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_4_1 : certified 45499064151385 44568461881440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_2 : certified 1865461630206785 1828368090993360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [41, 47] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 1046478475481855 1025074775612160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [41, 47] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [41, 47] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 41, 47] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 71051386445 69476198400 [47] := branch (takeCase (fun _ => quick 206416289207 (by decide)) (takeCase (fun _ => quick 21539648192761 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 2913106844245 2850178329600 [47] := branch (takeCase (fun _ => quick 10226121091807 (by decide)) (takeCase (fun _ => quick 928914832594001 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 119437380614045 116858965708800 [47] := branch (takeCase (fun _ => quick 948915678761927 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [41, 47] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1634181888235 1600847404800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 67001457417635 65672859011200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_3 : certified 2747059754123035 2692625334873600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [41, 47] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase row_3_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 37586183429405 36822385152000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_2 : certified 1541033520605605 1510594514688000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [41, 47] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 864482218876315 846917753337600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [41, 47] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [41, 47] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 41, 47] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1349976342455 1320057365760 [47] := branch (takeCase (fun _ => quick 10100354721869 (by decide)) (takeCase (fun _ => quick 305990742462787 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 55349030040655 54153781933440 [47] := branch (takeCase (fun _ => quick 113085037720453 (by decide)) (takeCase (fun _ => quick 11974770262802315 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_3 : certified 2269310231666855 2220336489208320 [47] := branch (takeCase (fun _ => quick 19831303986609149 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [41, 47] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 31049455876465 30416321802720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 1273027690935065 1247793392049680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [41, 47] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 714137485158695 699630403852800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [41, 47] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [41, 47] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 41, 47] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 25649550506645 25081099545600 [47] := branch (takeCase (fun _ => quick 133950888157727 (by decide)) (takeCase (fun _ => quick 5422608810493201 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 1051631570772445 1028922250406400 [47] := branch (takeCase (fun _ => quick 8867050021075207 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [41, 47] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 589939661652835 577910335363200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [41, 47] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [41, 47] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 41, 47] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 487341459626255 476540900962560 [47] := branch (takeCase (fun _ => quick 3262288467197765 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [41, 47] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [41, 47] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 41, 47] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [41, 47] := branch (capEnd (by decide))

private lemma row_3_7_3 : certified 119469975870816805 114256354232832000 [41, 47] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 41, 47] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (takeCase row_3_7_3 (capEnd (by decide)))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [41, 47] := branch (capEnd (by decide))

private lemma row_3_8_2 : certified 98692588762848665 94378263678563760 [41, 47] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 41, 47] := branch (takeCase row_3_8_1 (takeCase row_3_8_2 (capEnd (by decide))))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [41, 47] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 41, 47] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 41, 47] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2558637185 2495082240 [47] := branch (takeCase (fun _ => quick 20884197515 (by decide)) (takeCase (fun _ => quick 580120961893 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1903769794516549 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 104904124585 102357778560 [47] := branch (takeCase (fun _ => quick 941692643731 (by decide)) (takeCase (fun _ => quick 11117361469661 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4301069107985 4196728327680 [47] := branch (takeCase (fun _ => quick 5121420901211 (by decide)) (takeCase (fun _ => quick 915227901275797 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 176343833427385 172065920841600 [47] := branch (takeCase (fun _ => quick 1075755095881699 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [41, 47] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 58848655255 57490853280 [47] := branch (takeCase (fun _ => quick 390097445293 (by decide)) (takeCase (fun _ => quick 18892455075587 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2412794865455 2358493814320 [47] := branch (takeCase (fun _ => quick 20395009941989 (by decide)) (takeCase (fun _ => quick 761263968593595 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 98924589483655 96699615216960 [47] := branch (takeCase (fun _ => quick 34088443413853 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [41, 47] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1353519070865 1322393587200 [47] := branch (takeCase (fun _ => quick 4024062835931 (by decide)) (takeCase (fun _ => quick 33106067590933 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 55494281905465 54249622636800 [47] := branch (takeCase (fun _ => quick 217895910921571 (by decide)) (takeCase (fun _ => quick 20229818800042253 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_3 : certified 2275265558124065 2224266013670400 [47] := branch (takeCase (fun _ => quick 1014535831247531 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [41, 47] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 31130938629895 30415156467360 [47] := branch (takeCase (fun _ => quick 3605545459165 (by decide)) (takeCase (fun _ => quick 11110668658160915 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2 : certified 1276368483825695 1247745585553840 [47] := branch (takeCase (fun _ => quick 10380155583128981 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [41, 47] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 716011588487585 699548702711040 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [41, 47] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [41, 47] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 41, 47] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 48614106515 47531316672 [47] := branch (takeCase (fun _ => quick 1799134222505 (by decide)) (takeCase (fun _ => quick 82323079047655 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1993178367115 1949915681568 [47] := branch (takeCase (fun _ => quick 71587952931457 (by decide)) (takeCase (fun _ => quick 129470806699727 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 81720313051715 79947674642304 [47] := branch (takeCase (fun _ => quick 1668005209800857 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [41, 47] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 1118124449845 1095200754984 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_2 : certified 45843102443645 44929307162796 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_3 : certified 1879567200189445 1842127669883088 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [41, 47] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 25716862346435 25191597836160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 1054391356203835 1033455311231040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [41, 47] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 591487833968005 579408730703208 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [41, 47] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [41, 47] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 41, 47] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 923668023785 903219770880 [47] := branch (takeCase (fun _ => quick 3140792729555 (by decide)) (takeCase (fun _ => quick 313422590058397 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2 : certified 37870388975185 37053515838720 [47] := branch (takeCase (fun _ => quick 121852030144411 (by decide)) (takeCase (fun _ => quick 2193007243328597 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3 : certified 1552685947982585 1519215654620160 [47] := branch (takeCase (fun _ => quick 5116442158373411 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [41, 47] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 21244364547055 20811688887360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 871018946429255 853774760783840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [41, 47] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 488620384582265 478706478566400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [41, 47] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [41, 47] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 41, 47] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 17549692451915 17161300400832 [47] := branch (takeCase (fun _ => quick 676423780610369 (by decide)) (takeCase (fun _ => quick 7456554224475919 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 719537390528515 704021918824608 [47] := branch (takeCase (fun _ => quick 25616135519402329 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [41, 47] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 403642926394045 395424963402504 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [41, 47] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [41, 47] := branch (capEnd (by decide))

private lemma row_4_4_5 : certified 119783499644788915 114560260825754016 [41, 47] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 41, 47] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (takeCase row_4_4_5 (capEnd (by decide)))))))

private lemma row_4_5_1_1 : certified 333444156586385 326064832369920 [47] := branch (takeCase (fun _ => quick 2583980759491547 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [41, 47] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [41, 47] := branch (capEnd (by decide))

private lemma row_4_5_4 : certified 98951586663086495 94636759348190640 [41, 47] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 41, 47] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (takeCase row_4_5_4 (capEnd (by decide))))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [41, 47] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [41, 47] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 41, 47] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [41, 47] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 41, 47] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [41, 47] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 41, 47] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 41, 47] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 33262283405 32436149760 [47] := branch (takeCase (fun _ => quick 142684275959 (by decide)) (takeCase (fun _ => quick 3527258013625 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1363753619605 1330654429440 [47] := branch (takeCase (fun _ => quick 10050323202079 (by decide)) (takeCase (fun _ => quick 412263721048337 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 55913898403805 54557603896320 [47] := branch (takeCase (fun _ => quick 261657260410631 (by decide)) (takeCase (fun _ => quick 1989606677446825 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_4 : certified 2292469834556005 2236862532038400 [47] := branch (takeCase (fun _ => quick 11443228870841263 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [41, 47] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 765032518315 747382950720 [47] := branch (takeCase (fun _ => quick 6760820311585 (by decide)) (takeCase (fun _ => quick 89037893434607 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_2 : certified 31366333250915 30660495811680 [47] := branch (takeCase (fun _ => quick 84742606860089 (by decide)) (takeCase (fun _ => quick 3045150801436375 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 1286019663287515 1257098123111040 [47] := branch (takeCase (fun _ => quick 836856670275217 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [41, 47] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 17595747921245 17191159372800 [47] := branch (takeCase (fun _ => quick 106489338916487 (by decide)) (takeCase (fun _ => quick 4873581912039721 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 721425664771045 705246847603200 [47] := branch (takeCase (fun _ => quick 2360146175717167 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [41, 47] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 404702202188635 395398017080640 [47] := branch (takeCase (fun _ => quick 1048701682940689 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [41, 47] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [41, 47] := branch (capEnd (by decide))

private lemma row_5_1_7 : certified 120097846195832245 114543057647692800 [41, 47] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 41, 47] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (takeCase row_5_1_7 (capEnd (by decide)))))))))

private lemma row_5_2_1_1 : certified 631983384695 617908652928 [47] := branch (takeCase (fun _ => quick 2637910727693 (by decide)) (takeCase (fun _ => quick 597797292016003 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 25911318772495 25348966880832 [47] := branch (takeCase (fun _ => quick 451830919290181 (by decide)) (takeCase (fun _ => quick 29390684057861579 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 1062364069672295 1039322354224896 [47] := branch (takeCase (fun _ => quick 42658291802391485 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [41, 47] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 14535617847985 14237645211216 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 595960331767385 584082445212504 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [41, 47] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 334319210503655 327491586051840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [41, 47] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [41, 47] := branch (capEnd (by decide))

private lemma row_5_2_6 : certified 99211264248730985 94871532503284488 [41, 47] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 41, 47] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (takeCase row_5_2_6 (capEnd (by decide))))))))

private lemma row_5_3_1_1 : certified 12007684309205 11741886213120 [47] := branch (takeCase (fun _ => quick 12422236604255 (by decide)) (takeCase (fun _ => quick 3353197385167825 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 492315056677405 481696903457280 [47] := branch (takeCase (fun _ => quick 2465853611162695 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [41, 47] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 276176739111715 270552628160640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [41, 47] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [41, 47] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [41, 47] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 41, 47] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 228146001874895 223097459856768 [47] := branch (takeCase (fun _ => quick 6027328667847941 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [41, 47] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [41, 47] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 41, 47] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [41, 47] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 41, 47] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [41, 47] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 41, 47] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [41, 47] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 41, 47] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 41, 47] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 432409684265 421670027520 [47] := branch (takeCase (fun _ => quick 285599724563 (by decide)) (takeCase (fun _ => quick 1481024515933 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 17728797054865 17298510890880 [47] := branch (takeCase (fun _ => quick 121088265400795 (by decide)) (takeCase (fun _ => quick 1091793646720661 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 726880679249465 709248986288640 [47] := branch (takeCase (fun _ => quick 3952782066346595 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [41, 47] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 9945422738095 9715980217440 [47] := branch (takeCase (fun _ => quick 65594940094309 (by decide)) (takeCase (fun _ => quick 2587954949292491 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 407762332261895 398586521777360 [47] := branch (takeCase (fun _ => quick 3055518653671901 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [41, 47] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 228744722976185 223485114585600 [47] := branch (takeCase (fun _ => quick 1898321061449699 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [41, 47] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [41, 47] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 41, 47] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 8215784001035 8032814024256 [47] := branch (takeCase (fun _ => quick 26540295611393 (by decide)) (takeCase (fun _ => quick 17964842331300751 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 336847144042435 329536632471264 [47] := branch (takeCase (fun _ => quick 681561260109337 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [41, 47] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 188963032023805 185089423142232 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [41, 47] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [41, 47] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 41, 47] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 156099896019665 152644549962240 [47] := branch (takeCase (fun _ => quick 1228270215208475 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [41, 47] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [41, 47] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 41, 47] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [41, 47] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 41, 47] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [41, 47] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 41, 47] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [41, 47] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 41, 47] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 41, 47] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5621325895445 5481710438400 [47] := branch (takeCase (fun _ => quick 23221967510687 (by decide)) (takeCase (fun _ => quick 1803976818648721 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 230474361713245 224880644889600 [47] := branch (takeCase (fun _ => quick 986617227112327 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [41, 47] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 129290495595235 126307744684800 [47] := branch (takeCase (fun _ => quick 660435582977209 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [41, 47] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [41, 47] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 41, 47] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 106805192013455 104426583851520 [47] := branch (takeCase (fun _ => quick 798759145609925 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [41, 47] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2_1 : certified 2456519416309465 2406162536245440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [41, 47] := branch (takeCase row_7_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [41, 47] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 41, 47] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1_1 : certified 2029298648255645 1984379178700800 [47] := branch (takeCase (fun _ => quick 11588807146022087 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [41, 47] := branch (takeCase row_7_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [41, 47] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 41, 47] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [41, 47] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 41, 47] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [41, 47] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 41, 47] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 41, 47] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 73077236640785 71262235779840 [47] := branch (takeCase (fun _ => quick 364658872993883 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [41, 47] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_8_1_2_1 : certified 1680776442738055 1642000682760480 [47] := branch (takeCase (fun _ => quick 7677474587364445 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [41, 47] := branch (takeCase row_8_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [41, 47] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 41, 47] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1388467496174915 1357545591605952 [47] := branch (takeCase (fun _ => quick 3754833984721817 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [41, 47] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [41, 47] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 41, 47] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [41, 47] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 41, 47] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [41, 47] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 41, 47] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 41, 47] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 950004076330205 926409065218560 [47] := branch (takeCase (fun _ => quick 5713518162491399 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [41, 47] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [41, 47] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 41, 47] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [41, 47] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 41, 47] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [41, 47] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 41, 47] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_9_5 : certified 131288951464929635 120105075267814560 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 41, 47] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (takeCase row_9_5 (capEnd (by decide)))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [41, 47] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 41, 47] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [41, 47] := branch (capEnd (by decide))

private lemma row_10_2_2 : certified 131633491649558405 125865216633542316 [41, 47] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 41, 47] := branch (takeCase row_10_2_1 (takeCase row_10_2_2 (capEnd (by decide))))

private lemma row_10_3_1 : certified 108740710493113465 103801930022565120 [41, 47] := branch (capEnd (by decide))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 41, 47] := branch (takeCase row_10_3_1 (capEnd (by decide)))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 41, 47] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [41, 47] := branch (capEnd (by decide))

private lemma row_11_1_2 : certified 90065020602329435 85892273818209600 [41, 47] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 41, 47] := branch (takeCase row_11_1_1 (takeCase row_11_1_2 (capEnd (by decide))))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [41, 47] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 41, 47] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 41, 47] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [41, 47] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 41, 47] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 41, 47] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 41, 47] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 41, 47] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 41, 47] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 41, 47] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 41, 47, 57, 65, 69, 95, 115, 123, 141, 195, 205, 235, 247, 285, 299, 345, 437, 533, 611, 615, 705, 741, 779, 893, 897, 943, 1081, 1235, 1311, 1495, 1599, 1833, 1927, 2185, 2337, 2665, 2679, 2829, 3055, 3243, 3705, 3895, 4465, 4485, 4715, 5405, 5681, 5781, 6555, 7995, 9165, 9635, 10127, 11609, 11685, 12259, 13395, 14053, 14145, 16215, 17043, 17917, 20539, 25051, 28405, 28905, 30381, 34827, 36613, 36777, 42159, 44321, 50635, 53751, 58045, 61295, 61617, 70265, 75153, 85215, 89585, 102695, 109839, 125255, 132963, 151905, 174135, 183065, 183885, 210795, 221605, 232921, 267007, 268755, 308085, 375765, 475969, 549195, 576173, 664815, 698763, 801021, 842099, 1164605, 1335035, 1427907, 1728519, 2379845, 2526297, 2880865, 3493815, 4005105, 4210495, 7139535, 8642595, 10947287, 12631485, 32841861, 54736435]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 164209305 39 31 160931175 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*41^g*47^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*41^g*47^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 41 g*geomSum 47 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 164209305 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 41)) (Nat.le_self_pow hh.ne' 47))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 49^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 49^8 ≤ m := by
      rw [show 49^8=49^7*49 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 164209305*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*41^g*47^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*41^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (41^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 41),
      sigSum (by norm_num : Nat.Prime 47)]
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
  have lim : 3*N*49^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 164209305 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*41^(g-1)*47^(h-1)*m
  have en : 3*N*m = 164209305*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (32841861*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 164209305*M = 32841861*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (32841861*M) := (show Odd 32841861 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 47 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (41, 1, false), (47, 1, false)] 49 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*41^e5*47^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := caseK
