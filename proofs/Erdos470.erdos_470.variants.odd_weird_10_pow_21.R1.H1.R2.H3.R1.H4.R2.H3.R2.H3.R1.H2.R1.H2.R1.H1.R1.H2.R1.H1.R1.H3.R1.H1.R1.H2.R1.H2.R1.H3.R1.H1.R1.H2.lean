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

private def limit (N D : ℕ) := max 61 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*61*(3000000*61) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*61+1) ≤ N*u*(3000000*61) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*61+1) ≤ N*u^2*(3000000*61))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 61 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*61^3*(3000000*61)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*61 ≤ q := by omega
  have pp : 61 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*61 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 61^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<61) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 61^3 ≤ p^a*q^(b-1) := by
      have l : 61^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 61^3=61*61^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 61 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*61+1) ≤ N*p^a*(3000000*61) := by
    have t : D*(u+1)*(3000000*61+1) ≤ N*u*(3000000*61) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*61+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*61 ≤ q-3000000*61 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    61 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 61 n)
    (cap : 10^21 ≤ 3*(N*(61+2*n)^a)*(61+2*n) ∨
      D*(61+2*n)^2 ≤ N*(60+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 61+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (60+2*n) (by omega)
      rw [show 60+2*n+1 = 61+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (60+2*n)^2*x) eq
      have pos : 0 < (60+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-30) (by omega)
  rw [show 61+2*(k-30)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*61^2≤N*60^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*61^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*61^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*61^2) :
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
private lemma z_1_1_1_1_11_61 : safe 88822435 87091200 1 61 21 :=
  scan_sound 88822435 87091200 1 61 [(595717763,57),(3,0),(5,0),(676516349,47),(3,0),(190925713,42),(912488831,40),(3,0),(7,0),(1362205337,35),(3,0),(314419981,31),(5,0),(3,0),(1191534607,27),(7,0),(3,0),(5,0),(1390271639,23),(3,0),(360824683,21)] (by decide)
private lemma b_1_1_1_1_11 : barrier 88822435 87091200 1 := block (n:=21) z_1_1_1_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_61 : safe 88822435 87091200 2 61 21 :=
  scan_sound 88822435 87091200 2 61 [(65,0),(3,0),(5,0),(65320698047,0),(3,0),(29758685543,0),(25756658567,0),(3,0),(7,0),(81871946903,0),(3,0),(95,0),(5,0),(3,0),(60100640423,0),(7,0),(3,0),(5,0),(45166002167,0),(3,0),(67583067023,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 88822435 87091200 2 := block (n:=21) z_1_1_1_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_61 : safe 88822435 87091200 3 61 21 :=
  scan_sound 88822435 87091200 3 61 [(1455045800363,0),(3,0),(5,0),(4738955633621,0),(3,0),(2557619654113,0),(65,0),(3,0),(7,0),(7389238611257,0),(3,0),(3445,0),(5,0),(3,0),(9400101863167,0),(7,0),(3,0),(5,0),(13256574443351,0),(3,0),(12420366281443,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 88822435 87091200 3 := block (n:=21) z_1_1_1_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_61 : safe 88822435 87091200 4 61 21 :=
  scan_sound 88822435 87091200 4 61 [(152964270647303,0),(3,0),(5,0),(121721210830343,0),(3,0),(153738964421783,0),(110416215748823,0),(3,0),(7,0),(124542146619383,0),(3,0),(804070206275783,0),(5,0),(3,0),(884459412514583,0),(7,0),(3,0),(5,0),(1381220895204023,0),(3,0),(1635499475686823,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 88822435 87091200 4 := block (n:=21) z_1_1_1_1_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_61 : safe 88822435 87091200 5 61 21 :=
  scan_sound 88822435 87091200 5 61 [(65,0),(3,0),(5,0),(13392615007373549,0),(3,0),(20671859028482353,0),(34415376216586271,0),(3,0),(7,0),(51627677762978777,0),(3,0),(95,0),(5,0),(3,0),(83989439702924527,0),(7,0),(3,0),(5,0),(92863202457739799,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 88822435 87091200 5 := block (n:=21) z_1_1_1_1_15_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_61 : safe 88822435 87091200 6 61 1 :=
  scan_sound 88822435 87091200 6 61 [(451003955270624783,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 88822435 87091200 6 := block (n:=1) z_1_1_1_1_16_61 (by decide)
private lemma row_1_1_1_1_1 : certified 88822435 87091200 [] := by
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
private lemma z_1_1_1_1_21_61 : safe 5240523665 5139832320 1 61 22 :=
  scan_sound 5240523665 5139832320 1 61 [(42561814105,0),(3,0),(5,0),(62991905575,0),(3,0),(42011071139,0),(39846198157,0),(3,0),(7,0),(61074708283,0),(3,0),(61351484759,0),(5,0),(3,0),(30187996733,0),(7,0),(3,0),(5,0),(26087430997,0),(3,0),(57012826769,0),(65,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 5240523665 5139832320 1 := block (n:=22) z_1_1_1_1_21_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_61 : safe 5240523665 5139832320 2 61 22 :=
  scan_sound 5240523665 5139832320 2 61 [(65,0),(3,0),(5,0),(2290513005901,0),(3,0),(224587045573,0),(378767088421,0),(3,0),(7,0),(5730293825365,0),(3,0),(95,0),(5,0),(3,0),(7331310904453,0),(7,0),(3,0),(5,0),(4897331615605,0),(3,0),(6392663514301,0),(2654314506757,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 5240523665 5139832320 2 := block (n:=22) z_1_1_1_1_22_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_61 : safe 5240523665 5139832320 3 61 22 :=
  scan_sound 5240523665 5139832320 3 61 [(116260959821137,0),(3,0),(5,0),(177917922413359,0),(3,0),(238282995221651,0),(65,0),(3,0),(7,0),(44538955392283,0),(3,0),(3445,0),(5,0),(3,0),(377924107125773,0),(7,0),(3,0),(5,0),(146618073563029,0),(3,0),(460981980816761,0),(65,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 5240523665 5139832320 3 := block (n:=22) z_1_1_1_1_23_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_61 : safe 5240523665 5139832320 4 61 22 :=
  scan_sound 5240523665 5139832320 4 61 [(1796910117816997,0),(3,0),(5,0),(17235237599985829,0),(3,0),(16815909978031957,0),(7374603425285653,0),(3,0),(7,0),(28144175010280309,0),(3,0),(37178240442952933,0),(5,0),(3,0),(3124756813648597,0),(7,0),(3,0),(5,0),(75170299417733557,0),(3,0),(24872662819548037,0),(12339075373027285,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 5240523665 5139832320 4 := block (n:=22) z_1_1_1_1_24_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_61 : safe 5240523665 5139832320 5 61 2 :=
  scan_sound 5240523665 5139832320 5 61 [(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 5240523665 5139832320 5 := block (n:=2) z_1_1_1_1_25_61 (by decide)
private lemma b_1_1_1_1_26 : barrier 5240523665 5139832320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 5240523665 5139832320 [] := by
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

private lemma row_1_1_1_1 : certified 1505465 1451520 [59] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 39106657103 (by decide)) (takeCase (fun _ => quick 3321508006909 (by decide)) (takeCase (fun _ => quick 57616463423783 (by decide)) (takeCase (fun _ => quick 12360317020204549 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_61 : safe 4707589055 4617446400 1 61 22 :=
  scan_sound 4707589055 4617446400 1 61 [(55400147671,0),(3,0),(5,0),(38144127913,0),(3,0),(21843665261,0),(6545283427,0),(3,0),(7,0),(9251161429,0),(3,0),(56070171257,0),(5,0),(3,0),(1363357619,0),(7,0),(3,0),(5,0),(27451353883,0),(3,0),(7894385951,0),(65,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 4707589055 4617446400 1 := block (n:=22) z_1_1_1_2_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_61 : safe 4707589055 4617446400 2 61 22 :=
  scan_sound 4707589055 4617446400 2 61 [(65,0),(3,0),(5,0),(2369167700899,0),(3,0),(463938296491,0),(104165638219,0),(3,0),(7,0),(447179432731,0),(3,0),(95,0),(5,0),(3,0),(6561883962091,0),(7,0),(3,0),(5,0),(6003591677179,0),(3,0),(6297177836851,0),(8736538272619,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 4707589055 4617446400 2 := block (n:=22) z_1_1_1_2_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_61 : safe 4707589055 4617446400 3 61 22 :=
  scan_sound 4707589055 4617446400 3 61 [(192005757994591,0),(3,0),(5,0),(258682434029857,0),(3,0),(199709725418621,0),(65,0),(3,0),(7,0),(95519281054069,0),(3,0),(3445,0),(5,0),(3,0),(577359132352739,0),(7,0),(3,0),(5,0),(312536524507867,0),(3,0),(486171012800951,0),(65,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 4707589055 4617446400 3 := block (n:=22) z_1_1_1_2_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_61 : safe 4707589055 4617446400 4 61 22 :=
  scan_sound 4707589055 4617446400 4 61 [(10100126292443851,0),(3,0),(5,0),(18012025501580491,0),(3,0),(593814306467611,0),(20638774104906331,0),(3,0),(7,0),(26285088259190011,0),(3,0),(23609136058693771,0),(5,0),(3,0),(16130888135979931,0),(7,0),(3,0),(5,0),(17870566785598651,0),(3,0),(8602790474931691,0),(52641769886468251,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 4707589055 4617446400 4 := block (n:=22) z_1_1_1_2_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_61 : safe 4707589055 4617446400 5 61 2 :=
  scan_sound 4707589055 4617446400 5 61 [(65,0),(3,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 4707589055 4617446400 5 := block (n:=2) z_1_1_1_2_15_61 (by decide)
private lemma b_1_1_1_2_16 : barrier 4707589055 4617446400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 4707589055 4617446400 [] := by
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

private lemma row_1_1_1_2 : certified 79789645 76957440 [59] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 49532548097 (by decide)) (takeCase (fun _ => quick 2423232525811 (by decide)) (takeCase (fun _ => quick 153478662999209 (by decide)) (takeCase (fun _ => quick 3136518259967851 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 4228851185 4078771200 [59] := branch (takeCase (fun _ => quick 1037270447 (by decide)) (takeCase (fun _ => quick 2706952849693 (by decide)) (takeCase (fun _ => quick 49276524503687 (by decide)) (takeCase (fun _ => quick 5591583775351333 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 224129112805 216174900480 [59] := branch (takeCase (fun _ => quick 1482527021779 (by decide)) (takeCase (fun _ => quick 43815567247433 (by decide)) (takeCase (fun _ => quick 6394183468482379 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 11878842978665 11457269752320 [59] := branch (takeCase (fun _ => quick 68197207953383 (by decide)) (takeCase (fun _ => quick 457349412035653 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 629578677869245 607235296899840 [59] := branch (takeCase (fun _ => quick 3868231407483691 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [53, 59] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_61 : safe 2042916005 2006726400 1 61 26 :=
  scan_sound 2042916005 2006726400 1 61 [(17952362101,0),(3,0),(5,0),(10725853963,0),(3,0),(18826816151,0),(18794826457,0),(3,0),(7,0),(395,0),(3,0),(4209572987,0),(5,0),(3,0),(3817553609,0),(7,0),(3,0),(5,0),(22891404673,0),(3,0),(40891753421,1),(65,0),(3,0),(15328233443,0),(15120622789,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 2042916005 2006726400 1 := block (n:=26) z_1_1_2_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_61 : safe 2042916005 2006726400 2 61 26 :=
  scan_sound 2042916005 2006726400 2 61 [(65,0),(3,0),(5,0),(281946405529,0),(3,0),(748457559601,0),(86876571409,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(3110103544561,0),(7,0),(3,0),(5,0),(1922808150049,0),(3,0),(3139914413641,0),(3145755485809,0),(3,0),(65,0),(1644380374201,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 2042916005 2006726400 2 := block (n:=26) z_1_1_2_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_61 : safe 2042916005 2006726400 3 61 26 :=
  scan_sound 2042916005 2006726400 3 61 [(17007797036941,0),(3,0),(5,0),(73455671786227,0),(3,0),(79575530632391,0),(65,0),(3,0),(7,0),(395,0),(3,0),(3445,0),(5,0),(3,0),(102976757955929,0),(7,0),(3,0),(5,0),(46145703443137,0),(3,0),(346828819961621,0),(65,0),(3,0),(313980975728507,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 2042916005 2006726400 3 := block (n:=26) z_1_1_2_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_61 : safe 2042916005 2006726400 4 61 26 :=
  scan_sound 2042916005 2006726400 4 61 [(1839798857788561,0),(3,0),(5,0),(1089084289829521,0),(3,0),(6771840245185921,0),(969676725445441,0),(3,0),(7,0),(395,0),(3,0),(13733240994167761,0),(5,0),(3,0),(4954139810488321,0),(7,0),(3,0),(5,0),(34936363173517921,0),(3,0),(20148832586934001,0),(10237672906222081,0),(3,0),(31918890177184561,0),(50187051745198801,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 2042916005 2006726400 4 := block (n:=26) z_1_1_2_1_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_61 : safe 2042916005 2006726400 5 61 7 :=
  scan_sound 2042916005 2006726400 5 61 [(65,0),(3,0),(5,0),(220240925402939803,0),(3,0),(88036555141107191,0),(626598791760075577,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 2042916005 2006726400 5 := block (n:=7) z_1_1_2_1_15_61 (by decide)
private lemma b_1_1_2_1_16 : barrier 2042916005 2006726400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 2042916005 2006726400 [] := by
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

private lemma row_1_1_2_1 : certified 34625695 33445440 [59] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 4600336595 (by decide)) (takeCase (fun _ => quick 337144857481 (by decide)) (takeCase (fun _ => quick 67757430287243 (by decide)) (takeCase (fun _ => quick 187238346956401 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_61 : safe 108274548265 106393660800 1 61 27 :=
  scan_sound 108274548265 106393660800 1 61 [(596132005697,0),(3,0),(5,0),(1073762574911,0),(3,0),(1267414892827,0),(1029814517909,0),(3,0),(7,0),(395,0),(3,0),(899587593199,0),(5,0),(3,0),(1656618362053,0),(7,0),(3,0),(5,0),(330574726301,0),(3,0),(447261856057,0),(65,0),(3,0),(1478163693751,0),(2266270648913,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 108274548265 106393660800 1 := block (n:=27) z_1_1_2_2_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_61 : safe 108274548265 106393660800 2 61 27 :=
  scan_sound 108274548265 106393660800 2 61 [(65,0),(3,0),(5,0),(84948338962133,0),(3,0),(97612606115597,0),(105120841786733,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(44526309674957,0),(7,0),(3,0),(5,0),(100972088927933,0),(3,0),(123206602097477,0),(109188673994573,0),(3,0),(65,0),(89348713863797,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 108274548265 106393660800 2 := block (n:=27) z_1_1_2_2_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_61 : safe 108274548265 106393660800 3 61 27 :=
  scan_sound 108274548265 106393660800 3 61 [(2836662923568377,0),(3,0),(5,0),(1453225985709959,0),(3,0),(3545800514070667,0),(65,0),(3,0),(7,0),(395,0),(3,0),(3445,0),(5,0),(3,0),(9200172939964693,0),(7,0),(3,0),(5,0),(11454963038769629,0),(3,0),(17855100056897377,0),(65,0),(3,0),(6319141460641519,0),(65,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 108274548265 106393660800 3 := block (n:=27) z_1_1_2_2_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_61 : safe 108274548265 106393660800 4 61 10 :=
  scan_sound 108274548265 106393660800 4 61 [(204240738980489837,0),(3,0),(5,0),(55540534356452717,0),(3,0),(118349204543660957,0),(14481213520650077,0),(3,0),(7,0),(395,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 108274548265 106393660800 4 := block (n:=10) z_1_1_2_2_14_61 (by decide)
private lemma b_1_1_2_2_15 : barrier 108274548265 106393660800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 108274548265 106393660800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 108274548265 106393660800 [] := by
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

private lemma row_1_1_2_2 : certified 1835161835 1773227680 [59] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 369049745703 (by decide)) (takeCase (fun _ => quick 10585151091077 (by decide)) (takeCase (fun _ => quick 1743709036090239 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 97263577255 93981686400 [59] := branch (takeCase (fun _ => quick 1046870594089 (by decide)) (takeCase (fun _ => quick 38187370109291 (by decide)) (takeCase (fun _ => quick 66361468765969 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 5154969594515 4981029998560 [59] := branch (takeCase (fun _ => quick 45099328811813 (by decide)) (takeCase (fun _ => quick 1581945935115967 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 273213388509295 263994590543040 [59] := branch (takeCase (fun _ => quick 535479068399281 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [53, 59] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_3_1 : certified 796390985 769305600 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 42208722205 40787443200 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 2237062276865 2161748736000 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 118564300673845 114572697254400 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [53, 59] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 18316992655 17694089280 [59] := branch (takeCase (fun _ => quick 62982967249 (by decide)) (takeCase (fun _ => quick 5930086915811 (by decide)) (takeCase (fun _ => quick 674740146215929 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 970800610715 938114400160 [59] := branch (takeCase (fun _ => quick 5032319026733 (by decide)) (takeCase (fun _ => quick 577245073009399 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 51452432367895 49720390876800 [59] := branch (takeCase (fun _ => quick 81700756876441 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [53, 59] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_5_1 : certified 421290831065 406964113920 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 22328414046445 21576634410240 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 1183405944461585 1143569160115200 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [53, 59] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 9689689114495 9360174680640 [59] := branch (takeCase (fun _ => quick 95850952697281 (by decide)) (takeCase (fun _ => quick 6428701281014387 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 513553523068235 496262594642080 [59] := branch (takeCase (fun _ => quick 4158667971115997 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [53, 59] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 222862849633385 215284017715200 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [53, 59] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [53, 59] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [53, 59] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 53, 59] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_61 : safe 1687626265 1659087360 1 61 29 :=
  scan_sound 1687626265 1659087360 1 61 [(10279329233,0),(3,0),(5,0),(16371531695,0),(3,0),(16290419275,0),(20416823909,0),(3,0),(7,0),(13195880483,0),(3,0),(22714348639,0),(5,0),(3,0),(25545139093,0),(7,0),(3,0),(5,0),(32222934509,1),(3,0),(4493369929,0),(65,0),(3,0),(3887880103,0),(12577741793,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1687626265 1659087360 1 := block (n:=29) z_1_2_1_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_61 : safe 1687626265 1659087360 2 61 29 :=
  scan_sound 1687626265 1659087360 2 61 [(65,0),(3,0),(5,0),(1356362549285,0),(3,0),(1010281827293,0),(1772371346237,0),(3,0),(7,0),(483247073261,0),(3,0),(95,0),(5,0),(3,0),(2084842677149,0),(7,0),(3,0),(5,0),(2712909241613,0),(3,0),(2006426470421,0),(1179146922269,0),(3,0),(65,0),(1326237617861,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1687626265 1659087360 2 := block (n:=29) z_1_2_1_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_61 : safe 1687626265 1659087360 3 61 29 :=
  scan_sound 1687626265 1659087360 3 61 [(56878501591817,0),(3,0),(5,0),(54494416492919,0),(3,0),(4294637322427,0),(65,0),(3,0),(7,0),(38362423320323,0),(3,0),(3445,0),(5,0),(3,0),(170404311335653,0),(7,0),(3,0),(5,0),(62581582214189,0),(3,0),(155626644843505,0),(65,0),(3,0),(217138595604319,0),(65,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1687626265 1659087360 3 := block (n:=29) z_1_2_1_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_61 : safe 1687626265 1659087360 4 61 29 :=
  scan_sound 1687626265 1659087360 4 61 [(3498132335940797,0),(3,0),(5,0),(5908111278924989,0),(3,0),(1078482834556397,0),(2423653544279213,0),(3,0),(7,0),(9707884308792077,0),(3,0),(9180197994786557,0),(5,0),(3,0),(15052157305573229,0),(7,0),(3,0),(5,0),(8543768929106765,0),(3,0),(8892586918766237,0),(3573074042573933,0),(3,0),(43789897494154205,0),(12316838838680573,0),(3,0),(46850735615451149,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1687626265 1659087360 4 := block (n:=29) z_1_2_1_1_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_61 : safe 1687626265 1659087360 5 61 8 :=
  scan_sound 1687626265 1659087360 5 61 [(65,0),(3,0),(5,0),(412390517893257983,0),(3,0),(198296367826616875,0),(412237403644309829,0),(3,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1687626265 1659087360 5 := block (n:=8) z_1_2_1_1_15_61 (by decide)
private lemma b_1_2_1_1_16 : barrier 1687626265 1659087360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1687626265 1659087360 [] := by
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
private lemma z_1_2_1_1_21_61 : safe 99569949635 97913805696 1 61 30 :=
  scan_sound 99569949635 97913805696 1 61 [(4675781417059,0),(3,0),(5,0),(5920128019741,0),(3,0),(3076696492337,0),(5404033884895,0),(3,0),(7,0),(236725156153,0),(3,0),(6864580551725,0),(5,0),(3,0),(295938923375,0),(7,0),(3,0),(5,0),(5633574227191,0),(3,0),(4949007213131,0),(13,0),(3,0),(4182838843781,0),(1668125574547,0),(3,0),(19,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_21 : barrier 99569949635 97913805696 1 := block (n:=30) z_1_2_1_1_21_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_61 : safe 99569949635 97913805696 2 61 30 :=
  scan_sound 99569949635 97913805696 2 61 [(13,0),(3,0),(5,0),(219549733686559,0),(3,0),(66195831576391,0),(286494711367399,0),(3,0),(7,0),(398461369677943,0),(3,0),(19,0),(5,0),(3,0),(655613265149575,0),(7,0),(3,0),(5,0),(746725543646935,0),(3,0),(238219000487023,0),(169965657897607,0),(3,0),(13,0),(423772780579711,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_22 : barrier 99569949635 97913805696 2 := block (n:=30) z_1_2_1_1_22_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_23_61 : safe 99569949635 97913805696 3 61 30 :=
  scan_sound 99569949635 97913805696 3 61 [(16967181194427787,0),(3,0),(5,0),(3500629397950453,0),(3,0),(13545099466332545,0),(65,0),(3,0),(7,0),(738560752224217,0),(3,0),(3445,0),(5,0),(3,0),(8496683721860447,0),(7,0),(3,0),(5,0),(2452481770966711,0),(3,0),(18181114294417859,0),(65,0),(3,0),(20789332131305261,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_23 : barrier 99569949635 97913805696 3 := block (n:=30) z_1_2_1_1_23_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_24_61 : safe 99569949635 97913805696 4 61 10 :=
  scan_sound 99569949635 97913805696 4 61 [(120692916334382311,0),(3,0),(5,0),(1109608973431894759,0),(3,0),(191792331052244215,0),(272610835077740983,0),(3,0),(7,0),(3128308060490846551,0)] (by decide)
private lemma b_1_2_1_1_24 : barrier 99569949635 97913805696 4 := block (n:=10) z_1_2_1_1_24_61 (by decide)
private lemma b_1_2_1_1_25 : barrier 99569949635 97913805696 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_1_26 : barrier 99569949635 97913805696 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_2 : certified 99569949635 97913805696 [] := by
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

private lemma row_1_2_1_1 : certified 28603835 27651456 [59] := branch (takeCase row_1_2_1_1_1 (takeCase row_1_2_1_1_2 (takeCase (fun _ => quick 819241391957 (by decide)) (takeCase (fun _ => quick 11710346822191 (by decide)) (takeCase (fun _ => quick 3845484738692381 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 1516003255 1466039232 [59] := branch (takeCase (fun _ => quick 5788416313 (by decide)) (takeCase (fun _ => quick 1751667117275 (by decide)) (takeCase (fun _ => quick 8361140532385 (by decide)) (takeCase (fun _ => quick 16011941993872019 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 80348172515 77700591360 [59] := branch (takeCase (fun _ => quick 268223065973 (by decide)) (takeCase (fun _ => quick 8823431577103 (by decide)) (takeCase (fun _ => quick 2099298716979773 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 4258453143295 4118131854144 [59] := branch (takeCase (fun _ => quick 23691153446209 (by decide)) (takeCase (fun _ => quick 12326458776341555 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 225698016594635 218260988781696 [59] := branch (takeCase (fun _ => quick 2455927465088861 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [53, 59] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_61 : safe 38815404095 38228137920 1 61 36 :=
  scan_sound 38815404095 38228137920 1 61 [(0,0),(3,0),(5,0),(285904113961,0),(3,0),(182356704749,0),(463286155363,0),(3,0),(7,0),(395,0),(3,0),(163729623545,0),(5,0),(3,0),(184133241011,0),(7,0),(3,0),(5,0),(257068763803,0),(3,0),(84134364191,0),(65,0),(3,0),(784672103153,0),(108261301831,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(895147090025,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 38815404095 38228137920 1 := block (n:=36) z_1_2_2_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_61 : safe 38815404095 38228137920 2 61 36 :=
  scan_sound 38815404095 38228137920 2 61 [(0,0),(3,0),(5,0),(30813065315299,0),(3,0),(31409191245931,0),(3519774097099,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(60304422256747,0),(7,0),(3,0),(5,0),(47625372712507,0),(3,0),(2341606242739,0),(71584384096747,0),(3,0),(65,0),(21299677514179,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(23052739083427,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 38815404095 38228137920 2 := block (n:=36) z_1_2_2_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_61 : safe 38815404095 38228137920 3 61 36 :=
  scan_sound 38815404095 38228137920 3 61 [(0,0),(3,0),(5,0),(905170774268833,0),(3,0),(2679279578458877,0),(65,0),(3,0),(7,0),(395,0),(3,0),(3445,0),(5,0),(3,0),(3189227973842531,0),(7,0),(3,0),(5,0),(2854243627625563,0),(3,0),(7564376687212343,0),(65,0),(3,0),(2153242803548153,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(13717551507517793,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 38815404095 38228137920 3 := block (n:=36) z_1_2_2_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_61 : safe 38815404095 38228137920 4 61 19 :=
  scan_sound 38815404095 38228137920 4 61 [(0,0),(3,0),(5,0),(65478822362601547,0),(3,0),(83929537694712859,0),(207781720288321435,0),(3,0),(7,0),(395,0),(3,0),(245267477397744139,0),(5,0),(3,0),(184966801252741915,0),(7,0),(3,0),(5,0),(146198251479400507,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 38815404095 38228137920 4 := block (n:=19) z_1_2_2_1_14_61 (by decide)
private lemma b_1_2_2_1_15 : barrier 38815404095 38228137920 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 38815404095 38228137920 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 38815404095 38228137920 [] := by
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

private lemma row_1_2_2_1 : certified 657888205 637135632 [59] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 903740671697 (by decide)) (takeCase (fun _ => quick 20365850882035 (by decide)) (takeCase (fun _ => quick 1945517827855817 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 34868074865 33779987304 [59] := branch (takeCase (fun _ => quick 331767759215 (by decide)) (takeCase (fun _ => quick 61966708030261 (by decide)) (takeCase (fun _ => quick 487423128522311 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 1848007967845 1790351125920 [59] := branch (takeCase (fun _ => quick 10335705663571 (by decide)) (takeCase (fun _ => quick 606284899911689 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 97944422295785 94888621472568 [59] := branch (takeCase (fun _ => quick 148029452421671 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [53, 59] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_3_1 : certified 15131428715 14655271680 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 801965721895 777000792960 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 42504183260435 41181313420800 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [53, 59] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_4_1 : certified 348022860445 337072400784 [59] := branch (takeCase (fun _ => quick 2756132299 (by decide)) (takeCase (fun _ => quick 913917587070305 (by decide)) (takeCase (fun _ => quick 3208794078699715 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 18445211603585 17871079323048 [59] := branch (takeCase (fun _ => quick 139174914338783 (by decide)) (takeCase (fun _ => quick 61843260046538773 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 977596214990005 947173446203040 [59] := branch (takeCase (fun _ => quick 11095610813110819 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [53, 59] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 8004525790235 7752666370176 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 424239866882455 411034885515072 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [53, 59] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 184104093175405 178311327666192 [59] := branch (takeCase (fun _ => quick 670700999009371 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [53, 59] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [53, 59] := branch (capEnd (by decide))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [53, 59] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 53, 59] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_61 : safe 32064899035 31527014400 1 61 29 :=
  scan_sound 32064899035 31527014400 1 61 [(229617092363,0),(3,0),(5,0),(115132097909,0),(3,0),(154826197993,0),(401072991911,0),(3,0),(7,0),(484587895217,0),(3,0),(271008613381,0),(5,0),(3,0),(526492040887,0),(7,0),(3,0),(5,0),(25310768639,0),(3,0),(8451210163,0),(65,0),(3,0),(643703350429,0),(444928407227,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 32064899035 31527014400 1 := block (n:=29) z_1_3_1_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_61 : safe 32064899035 31527014400 2 61 29 :=
  scan_sound 32064899035 31527014400 2 61 [(65,0),(3,0),(5,0),(7335654822887,0),(3,0),(28468765633103,0),(3672215488367,0),(3,0),(7,0),(10361281672703,0),(3,0),(95,0),(5,0),(3,0),(35122262918543,0),(7,0),(3,0),(5,0),(37732896840287,0),(3,0),(35884755762743,0),(29016736796687,0),(3,0),(65,0),(8585330297543,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 32064899035 31527014400 2 := block (n:=29) z_1_3_1_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_61 : safe 32064899035 31527014400 3 61 29 :=
  scan_sound 32064899035 31527014400 3 61 [(732744904590323,0),(3,0),(5,0),(220016059454861,0),(3,0),(1891040942743993,0),(65,0),(3,0),(7,0),(2072113599193937,0),(3,0),(3445,0),(5,0),(3,0),(816161655851047,0),(7,0),(3,0),(5,0),(4446927452889791,0),(3,0),(2392599114085483,0),(65,0),(3,0),(1526951556951301,0),(65,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 32064899035 31527014400 3 := block (n:=29) z_1_3_1_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_61 : safe 32064899035 31527014400 4 61 20 :=
  scan_sound 32064899035 31527014400 4 61 [(53589651643402223,0),(3,0),(5,0),(127378579176639983,0),(3,0),(84962658383138303,0),(32847616904099903,0),(3,0),(7,0),(99251126760688223,0),(3,0),(100251186459908783,0),(5,0),(3,0),(299330787789823103,0),(7,0),(3,0),(5,0),(166451542921914143,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 32064899035 31527014400 4 := block (n:=20) z_1_3_1_1_14_61 (by decide)
private lemma b_1_3_1_1_15 : barrier 32064899035 31527014400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 32064899035 31527014400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 32064899035 31527014400 [] := by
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

private lemma row_1_3_1_1 : certified 543472865 525450240 [59] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 169263185389 (by decide)) (takeCase (fun _ => quick 11438992320503 (by decide)) (takeCase (fun _ => quick 411610810394485 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 28804061845 27858593280 [59] := branch (takeCase (fun _ => quick 175266988291 (by decide)) (takeCase (fun _ => quick 15810786377177 (by decide)) (takeCase (fun _ => quick 1734757975291 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 1526615277785 1476515174400 [59] := branch (takeCase (fun _ => quick 6506060983127 (by decide)) (takeCase (fun _ => quick 161936335334293 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 80910609722605 78255313973760 [59] := branch (takeCase (fun _ => quick 686355223989979 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [53, 59] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_2_1 : certified 12499875895 12107249280 [59] := branch (takeCase (fun _ => quick 143846771641 (by decide)) (takeCase (fun _ => quick 2843455426331 (by decide)) (takeCase (fun _ => quick 215596754330401 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 662493422435 641908420160 [59] := branch (takeCase (fun _ => quick 3730376236277 (by decide)) (takeCase (fun _ => quick 224430891188879 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 35112151389055 34021370476800 [59] := branch (takeCase (fun _ => quick 274369026003649 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [53, 59] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_3_1 : certified 287497145585 278488627200 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 15237348716005 14765054438400 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 807579481948265 782553042432000 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [53, 59] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 6612434348455 6405260319360 [59] := branch (takeCase (fun _ => quick 64167666706729 (by decide)) (takeCase (fun _ => quick 1592870771546219 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 350459020468115 339597412857920 [59] := branch (takeCase (fun _ => quick 1100149272570533 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [53, 59] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 152085990014465 147321009239040 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [53, 59] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [53, 59] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 53, 59] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 10325984435 9983627136 [59] := branch (takeCase (fun _ => quick 37817982917 (by decide)) (takeCase (fun _ => quick 33223952309119 (by decide)) (takeCase (fun _ => quick 170662972480781 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 547277175055 529317120192 [59] := branch (takeCase (fun _ => quick 625935579985 (by decide)) (takeCase (fun _ => quick 1186488391202915 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 29005690277915 28053992252160 [59] := branch (takeCase (fun _ => quick 64840419657773 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [53, 59] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 237497642005 230039408592 [59] := branch (takeCase (fun _ => quick 986767816003 (by decide)) (takeCase (fun _ => quick 801091925056121 (by decide)) (takeCase (fun _ => quick 5156876905998715 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 12587375026265 12196348644424 [59] := branch (takeCase (fun _ => quick 77882858834327 (by decide)) (takeCase (fun _ => quick 34695797586368413 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 667130876392045 646410738143520 [59] := branch (takeCase (fun _ => quick 7130362788919771 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [53, 59] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 5462445766115 5291322382080 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 289509625604095 280538073701760 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [53, 59] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 125636252620645 121700830772304 [59] := branch (takeCase (fun _ => quick 925741995493267 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [53, 59] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [53, 59] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 53, 59] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 196193704265 189688988160 [59] := branch (takeCase (fun _ => quick 1610901102023 (by decide)) (takeCase (fun _ => quick 47481058110949 (by decide)) (takeCase (fun _ => quick 3146490557895263 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 10398266326045 10057029131520 [59] := branch (takeCase (fun _ => quick 69294314326411 (by decide)) (takeCase (fun _ => quick 412217192577521 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 551108115280385 533026056729600 [59] := branch (takeCase (fun _ => quick 1132042305302207 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [53, 59] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 4512455198095 4370750435520 [59] := branch (takeCase (fun _ => quick 33785194986961 (by decide)) (takeCase (fun _ => quick 1878898926062435 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 239160125499035 231730712905440 [59] := branch (takeCase (fun _ => quick 2604285244249517 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [53, 59] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 103786469556185 100535163724800 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [53, 59] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [53, 59] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 53, 59] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3727680381035 3604090847616 [59] := branch (takeCase (fun _ => quick 407390150141 (by decide)) (takeCase (fun _ => quick 6786509970978727 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 197567060194855 191083557346752 [59] := branch (takeCase (fun _ => quick 962080826285737 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [53, 59] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 85736648763805 83044259947152 [59] := branch (takeCase (fun _ => quick 646638620558155 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [53, 59] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [53, 59] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 53, 59] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 70825927239665 68477726177280 [59] := branch (takeCase (fun _ => quick 571407804145583 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [53, 59] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [53, 59] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 53, 59] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1345692617553635 1301076797440896 [59] := branch (takeCase (fun _ => quick 7649821822015349 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [53, 59] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [53, 59] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 53, 59] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [53, 59] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 53, 59] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [53, 59] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 53, 59] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 53, 59] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_61 : safe 1154691655 1138406400 1 61 41 :=
  scan_sound 1154691655 1138406400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(4755510421,0),(8349214907,0),(3,0),(7,0),(13312021949,0),(3,0),(12758259457,0),(5,0),(3,0),(892704139,0),(7,0),(3,0),(5,0),(5921956403,0),(3,0),(7847014231,0),(65,0),(3,0),(6296250553,0),(10964118719,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(22135202093,0),(3,0),(27896962801,1),(7,0),(3,0),(115,0),(6976147289,0),(3,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1154691655 1138406400 1 := block (n:=41) z_2_1_1_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_61 : safe 1154691655 1138406400 2 61 41 :=
  scan_sound 1154691655 1138406400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(392291275331,0),(1166472548579,0),(3,0),(7,0),(291228761651,0),(3,0),(95,0),(5,0),(3,0),(91259059331,0),(7,0),(3,0),(5,0),(1541144093459,0),(3,0),(427225808651,0),(752630118659,0),(3,0),(65,0),(63063861851,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1199925559379,0),(3,0),(353869764731,0),(7,0),(3,0),(1506265399139,0),(65,0),(3,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1154691655 1138406400 2 := block (n:=41) z_2_1_1_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_61 : safe 1154691655 1138406400 3 61 41 :=
  scan_sound 1154691655 1138406400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(30249497508901,0),(65,0),(3,0),(7,0),(75982690503389,0),(3,0),(3445,0),(5,0),(3,0),(153434081561659,0),(7,0),(3,0),(5,0),(129433500119027,0),(3,0),(93275904170671,0),(65,0),(3,0),(89666061904897,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(61319237422637,0),(3,0),(456578211589801,0),(7,0),(3,0),(115,0),(533981938871009,0),(3,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1154691655 1138406400 3 := block (n:=41) z_2_1_1_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_61 : safe 1154691655 1138406400 4 61 41 :=
  scan_sound 1154691655 1138406400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(973861783370291,0),(5602342365273971,0),(3,0),(7,0),(4136194645925651,0),(3,0),(5266074803325731,0),(5,0),(3,0),(3086295226839731,0),(7,0),(3,0),(5,0),(11706291204828371,0),(3,0),(528153702378371,0),(7610827719098291,0),(3,0),(28901830834991171,0),(32285114827424291,0),(3,0),(26669879317944851,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5947572292409171,0),(3,0),(33638038788273251,0),(7,0),(3,0),(45295865506487411,0),(17277373870712771,0),(3,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1154691655 1138406400 4 := block (n:=41) z_2_1_1_1_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_61 : safe 1154691655 1138406400 5 61 11 :=
  scan_sound 1154691655 1138406400 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(159566273569444021,0),(223518941433721307,0),(3,0),(7,0),(600499345350136829,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 1154691655 1138406400 5 := block (n:=11) z_2_1_1_1_15_61 (by decide)
private lemma b_2_1_1_1_16 : barrier 1154691655 1138406400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1154691655 1138406400 [] := by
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

private lemma row_2_1_1_1 : certified 19571045 18973440 [59] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 7946548681 (by decide)) (takeCase (fun _ => quick 344582761931 (by decide)) (takeCase (fun _ => quick 12307918201009 (by decide)) (takeCase (fun _ => quick 1481138281664771 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2 : certified 1037265385 1005943680 [59] := branch (takeCase (fun _ => quick 428680807 (by decide)) (takeCase (fun _ => quick 515882464709 (by decide)) (takeCase (fun _ => quick 6564577622527 (by decide)) (takeCase (fun _ => quick 46205796061325 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 54975065405 53315366400 [59] := branch (takeCase (fun _ => quick 103348898219 (by decide)) (takeCase (fun _ => quick 7572533705041 (by decide)) (takeCase (fun _ => quick 52484037833699 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 2913678466465 2825714770560 [59] := branch (takeCase (fun _ => quick 23332650180703 (by decide)) (takeCase (fun _ => quick 1360196467099565 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 154424958722645 149762883191040 [59] := branch (takeCase (fun _ => quick 1125540293536451 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [53, 59] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_61 : safe 26557908065 26230780800 1 61 48 :=
  scan_sound 26557908065 26230780800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(246688069799,0),(5,0),(3,0),(200348843693,0),(7,0),(3,0),(5,0),(396592014661,0),(3,0),(411842915777,0),(65,0),(3,0),(549663729071,0),(29786540953,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(251108233051,0),(3,0),(528735588407,0),(7,0),(3,0),(115,0),(503437692943,0),(3,0),(11,0),(5,0),(3,0),(367895624273,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_157 : safe 26557908065 26230780800 1 157 3 :=
  scan_sound 26557908065 26230780800 1 157 [(78955600681,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 26557908065 26230780800 1 := block (n:=51) (join z_2_1_2_1_11_61 z_2_1_2_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_61 : safe 26557908065 26230780800 2 61 48 :=
  scan_sound 26557908065 26230780800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(25271688530677,0),(7,0),(3,0),(5,0),(25410465683173,0),(3,0),(33140254339117,0),(24976562223733,0),(3,0),(65,0),(21729996475357,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(20751929325733,0),(3,0),(33532300262077,0),(7,0),(3,0),(27726756197653,0),(65,0),(3,0),(11,0),(5,0),(3,0),(57876197772877,0),(20481343349077,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_157 : safe 26557908065 26230780800 2 157 3 :=
  scan_sound 26557908065 26230780800 2 157 [(104162833213693,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 26557908065 26230780800 2 := block (n:=51) (join z_2_1_2_1_12_61 z_2_1_2_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_61 : safe 26557908065 26230780800 3 61 48 :=
  scan_sound 26557908065 26230780800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(3445,0),(5,0),(3,0),(1867903814347133,0),(7,0),(3,0),(5,0),(387897359433349,0),(3,0),(2778064650959657,0),(65,0),(3,0),(6293393673392039,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(190868323773019,0),(3,0),(11710055485578047,0),(7,0),(3,0),(115,0),(12164849049610183,0),(3,0),(11,0),(5,0),(3,0),(11352820904611673,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_157 : safe 26557908065 26230780800 3 157 3 :=
  scan_sound 26557908065 26230780800 3 157 [(6021546162859489,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 26557908065 26230780800 3 := block (n:=51) (join z_2_1_2_1_13_61 z_2_1_2_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_61 : safe 26557908065 26230780800 4 61 22 :=
  scan_sound 26557908065 26230780800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(160164878416805077,0),(5,0),(3,0),(95954003608058437,0),(7,0),(3,0),(5,0),(178641380255199397,0),(3,0),(264374923635957877,0),(448161722825997637,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 26557908065 26230780800 4 := block (n:=22) z_2_1_2_1_14_61 (by decide)
private lemma b_2_1_2_1_15 : barrier 26557908065 26230780800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 26557908065 26230780800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 26557908065 26230780800 [] := by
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

private lemma row_2_1_2_1 : certified 450134035 437179680 [59] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 239947485119 (by decide)) (takeCase (fun _ => quick 9478149220717 (by decide)) (takeCase (fun _ => quick 995084080532951 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 23857103855 23178618960 [59] := branch (takeCase (fun _ => quick 45614129009 (by decide)) (takeCase (fun _ => quick 3761287975219 (by decide)) (takeCase (fun _ => quick 554472823261529 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 1264426504315 1228474900800 [59] := branch (takeCase (fun _ => quick 6134601536653 (by decide)) (takeCase (fun _ => quick 644745139411607 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 67014604728695 65109177838320 [59] := branch (takeCase (fun _ => quick 365715954199481 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [53, 59] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_3_1 : certified 10353082805 10055923200 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 548713388665 533150150400 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 29081809599245 28257144192000 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [53, 59] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 238120904515 231287024160 [59] := branch (takeCase (fun _ => quick 1235653471573 (by decide)) (takeCase (fun _ => quick 39081793552655 (by decide)) (takeCase (fun _ => quick 888726957697693 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 12620407939295 12262495373520 [59] := branch (takeCase (fun _ => quick 145866996134561 (by decide)) (takeCase (fun _ => quick 3789712842244339 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 668881620782635 649916537889600 [59] := branch (takeCase (fun _ => quick 652103377082557 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [53, 59] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 5476780803845 5319602346240 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 290269382603785 282037435505280 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [53, 59] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 125965958488435 122350854754080 [59] := branch (takeCase (fun _ => quick 1006546082600197 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [53, 59] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [53, 59] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 53, 59] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_61 : safe 21939141445 21686641920 1 61 48 :=
  scan_sound 21939141445 21686641920 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(286817548201,0),(7,0),(3,0),(5,0),(90384792929,0),(3,0),(317413646893,0),(65,0),(3,0),(461838939523,0),(207131912741,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(291805032811,0),(7,0),(3,0),(115,0),(297227605091,0),(3,0),(11,0),(5,0),(3,0),(464745180541,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_157 : safe 21939141445 21686641920 1 157 9 :=
  scan_sound 21939141445 21686641920 1 157 [(592234986101,0),(3,0),(7,0),(581823738443,0),(3,0),(373201531735,0),(13,0),(3,0),(242022052837,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 21939141445 21686641920 1 := block (n:=57) (join z_2_2_1_1_11_61 z_2_2_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_61 : safe 21939141445 21686641920 2 61 48 :=
  scan_sound 21939141445 21686641920 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(2745535090385,0),(7,0),(3,0),(5,0),(4091256041729,0),(3,0),(12702153116201,0),(43841603025233,0),(3,0),(65,0),(6354454903193,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(35972320886009,0),(7,0),(3,0),(57989761443185,0),(65,0),(3,0),(11,0),(5,0),(3,0),(69571857813065,0),(65856022756529,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_157 : safe 21939141445 21686641920 2 157 9 :=
  scan_sound 21939141445 21686641920 2 157 [(9627254082233,0),(3,0),(7,0),(95,0),(3,0),(28069294488785,0),(13,0),(3,0),(65130521415449,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 21939141445 21686641920 2 := block (n:=57) (join z_2_2_1_1_12_61 z_2_2_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_61 : safe 21939141445 21686641920 3 61 48 :=
  scan_sound 21939141445 21686641920 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(383575485697081,0),(7,0),(3,0),(5,0),(1558329259994273,0),(3,0),(1723246615246453,0),(65,0),(3,0),(1479896597095963,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(3642673115903443,0),(7,0),(3,0),(115,0),(6162753394350011,0),(3,0),(11,0),(5,0),(3,0),(4478640325888741,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_157 : safe 21939141445 21686641920 3 157 9 :=
  scan_sound 21939141445 21686641920 3 157 [(3270083334827213,0),(3,0),(7,0),(16975153008216947,0),(3,0),(16003512755303623,0),(13,0),(3,0),(14452053997912477,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 21939141445 21686641920 3 := block (n:=57) (join z_2_2_1_1_13_61 z_2_2_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_61 : safe 21939141445 21686641920 4 61 24 :=
  scan_sound 21939141445 21686641920 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(211134919224712673,0),(7,0),(3,0),(5,0),(302039183037308993,0),(3,0),(383152188929925329,0),(366831961097861345,0),(3,0),(176092939155880721,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 21939141445 21686641920 4 := block (n:=24) z_2_2_1_1_14_61 (by decide)
private lemma b_2_2_1_1_15 : barrier 21939141445 21686641920 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 21939141445 21686641920 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 21939141445 21686641920 [] := by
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

private lemma row_2_2_1_1 : certified 371849855 361444032 [59] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 81216983155 (by decide)) (takeCase (fun _ => quick 5465411757161 (by decide)) (takeCase (fun _ => quick 1817463588292267 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 19708042315 19163227104 [59] := branch (takeCase (fun _ => quick 119242771549 (by decide)) (takeCase (fun _ => quick 12456819479687 (by decide)) (takeCase (fun _ => quick 434827276844005 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 1044526242695 1015657729920 [59] := branch (takeCase (fun _ => quick 1332150217481 (by decide)) (takeCase (fun _ => quick 629565111804811 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 55359890862835 53829866379168 [59] := branch (takeCase (fun _ => quick 592932707175301 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [53, 59] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_2_1 : certified 8552546665 8328272904 [59] := branch (takeCase (fun _ => quick 3486883783 (by decide)) (takeCase (fun _ => quick 4705674447653 (by decide)) (takeCase (fun _ => quick 137309932648447 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 453284973245 441552691188 [59] := branch (takeCase (fun _ => quick 5241744570443 (by decide)) (takeCase (fun _ => quick 171044574057253 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 24024103581985 23402446860240 [59] := branch (takeCase (fun _ => quick 322873765087 (by decide)) (takeCase (fun _ => quick 3369719829326237 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 1273277489845205 1240329837819996 [59] := branch (takeCase (fun _ => quick 3195890726859059 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [53, 59] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 196708573295 191565336960 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 10425554384635 10156510365120 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 552554382385655 538298596857600 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [53, 59] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 4524297185785 4406017810248 [59] := branch (takeCase (fun _ => quick 22224765908023 (by decide)) (takeCase (fun _ => quick 2568935717786237 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 239787750846605 233600536865556 [59] := branch (takeCase (fun _ => quick 2379114736662971 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [53, 59] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 104058835273055 101338424695872 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [53, 59] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [53, 59] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 53, 59] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 7065147245 6868385280 [59] := branch (takeCase (fun _ => quick 74909635931 (by decide)) (takeCase (fun _ => quick 616188040033 (by decide)) (takeCase (fun _ => quick 55889088693011 (by decide)) (takeCase (fun _ => quick 10949776406478601 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 374452803985 364151612160 [59] := branch (takeCase (fun _ => quick 1358041874767 (by decide)) (takeCase (fun _ => quick 38507053796861 (by decide)) (takeCase (fun _ => quick 12414465085712167 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 19845998611205 19300162636800 [59] := branch (takeCase (fun _ => quick 152857361697779 (by decide)) (takeCase (fun _ => quick 4867343999976361 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 1051837926393865 1022908746942720 [59] := branch (takeCase (fun _ => quick 3396276343933063 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [53, 59] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 162498386635 158259044160 [59] := branch (takeCase (fun _ => quick 646496153437 (by decide)) (takeCase (fun _ => quick 49215035569607 (by decide)) (takeCase (fun _ => quick 4163764813200997 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 8612414491655 8390660063520 [59] := branch (takeCase (fun _ => quick 65930905402889 (by decide)) (takeCase (fun _ => quick 2949680748040267 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 456457968057715 444707914089600 [59] := branch (takeCase (fun _ => quick 2064630705584773 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [53, 59] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 3737462892605 3640244198400 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 198085533308065 193000354444800 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [53, 59] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 85961646529915 83725902745920 [59] := branch (takeCase (fun _ => quick 470760290774413 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [53, 59] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [53, 59] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 53, 59] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 134237797655 130500268992 [59] := branch (takeCase (fun _ => quick 1509010540697 (by decide)) (takeCase (fun _ => quick 250019854459195 (by decide)) (takeCase (fun _ => quick 5115265176640769 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 7114603275715 6918930928224 [59] := branch (takeCase (fun _ => quick 18510264709333 (by decide)) (takeCase (fun _ => quick 17722158510812207 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 377073973612895 366705755867520 [59] := branch (takeCase (fun _ => quick 4324069388905121 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [53, 59] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 3087469346065 3006943698024 [59] := branch (takeCase (fun _ => quick 29606898306415 (by decide)) (takeCase (fun _ => quick 10494378561907493 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 163635875341445 159423700137828 [59] := branch (takeCase (fun _ => quick 1848309763495523 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [53, 59] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 71011794959495 69165142565760 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [53, 59] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [53, 59] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 53, 59] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2550518155445 2479506059520 [59] := branch (takeCase (fun _ => quick 17708710020131 (by decide)) (takeCase (fun _ => quick 1118212771154233 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 135177462238585 131459737933440 [59] := branch (takeCase (fun _ => quick 287811281982967 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [53, 59] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 58661917575235 57131952121440 [59] := branch (takeCase (fun _ => quick 520172561077717 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [53, 59] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3_1 : certified 1349224104230405 1314138211545600 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [53, 59] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [53, 59] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 53, 59] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 48459844953455 47110616079552 [59] := branch (takeCase (fun _ => quick 469592888136113 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [53, 59] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_2_1 : certified 1114576433929465 1085507112166344 [59] := branch (takeCase (fun _ => quick 8607863078332951 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [53, 59] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [53, 59] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 53, 59] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 920737054115645 895101706460160 [59] := branch (takeCase (fun _ => quick 2892928856441771 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [53, 59] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [53, 59] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 53, 59] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [53, 59] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 53, 59] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [53, 59] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 53, 59] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 53, 59] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_61 : safe 15010991515 14805504000 1 61 43 :=
  scan_sound 15010991515 14805504000 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(37278165479,0),(3,0),(7,0),(46066421873,0),(3,0),(8313143749,0),(5,0),(3,0),(26916685303,0),(7,0),(3,0),(5,0),(103700142911,0),(3,0),(86869268467,0),(65,0),(3,0),(37332517981,0),(81199859963,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(144674684321,0),(3,0),(236639837557,0),(7,0),(3,0),(115,0),(322291715453,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 15010991515 14805504000 1 := block (n:=43) z_3_1_1_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_61 : safe 15010991515 14805504000 2 61 43 :=
  scan_sound 15010991515 14805504000 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(9733646484287,0),(3,0),(95,0),(5,0),(3,0),(17009896824527,0),(7,0),(3,0),(5,0),(4866218741663,0),(3,0),(15212034901367,0),(30152017226063,0),(3,0),(65,0),(34224957836807,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(29040817926623,0),(3,0),(30257814497447,0),(7,0),(3,0),(41174939786543,0),(65,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 15010991515 14805504000 2 := block (n:=43) z_3_1_1_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_61 : safe 15010991515 14805504000 3 61 43 :=
  scan_sound 15010991515 14805504000 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(182958478619153,0),(3,0),(3445,0),(5,0),(3,0),(1729289569616743,0),(7,0),(3,0),(5,0),(2565081420103679,0),(3,0),(597249407658667,0),(65,0),(3,0),(1896446784400069,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5553793456332449,0),(3,0),(2800937286157837,0),(7,0),(3,0),(115,0),(5537281381862693,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 15010991515 14805504000 3 := block (n:=43) z_3_1_1_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_61 : safe 15010991515 14805504000 4 61 29 :=
  scan_sound 15010991515 14805504000 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(21041853068795807,0),(3,0),(114383088674642927,0),(5,0),(3,0),(159865095737047487,0),(7,0),(3,0),(5,0),(76981359277427807,0),(3,0),(257300691835209167,0),(42354061706006207,0),(3,0),(214712907248442767,0),(143151384291384047,0),(3,0),(251841229483340447,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 15010991515 14805504000 4 := block (n:=29) z_3_1_1_1_14_61 (by decide)
private lemma b_3_1_1_1_15 : barrier 15010991515 14805504000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 15010991515 14805504000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 15010991515 14805504000 [] := by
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

private lemma row_3_1_1_1 : certified 254423585 246758400 [59] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 86395639213 (by decide)) (takeCase (fun _ => quick 4226373828407 (by decide)) (takeCase (fun _ => quick 110165653126453 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 13484450005 13082764800 [59] := branch (takeCase (fun _ => quick 95198038339 (by decide)) (takeCase (fun _ => quick 1989750292121 (by decide)) (takeCase (fun _ => quick 190666460092219 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 714675850265 693391104000 [59] := branch (takeCase (fun _ => quick 743742311063 (by decide)) (takeCase (fun _ => quick 445456452924757 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 37877820064045 36749733081600 [59] := branch (takeCase (fun _ => quick 226754497548571 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [53, 59] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_2_1 : certified 5851742455 5685724800 [59] := branch (takeCase (fun _ => quick 25568683129 (by decide)) (takeCase (fun _ => quick 2797925610971 (by decide)) (takeCase (fun _ => quick 77475545699809 (by decide)) (takeCase (fun _ => quick 9495505175903891 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 310142350115 301448705600 [59] := branch (takeCase (fun _ => quick 2874383879093 (by decide)) (takeCase (fun _ => quick 148246011343887 (by decide)) (takeCase (fun _ => quick 12069256017443453 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 16437544556095 15976886688000 [59] := branch (takeCase (fun _ => quick 97529155332481 (by decide)) (takeCase (fun _ => quick 9610152690694259 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 871189861473035 846775099755200 [59] := branch (takeCase (fun _ => quick 8960815618290077 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [53, 59] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 134590076465 130781952000 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 7133274052645 6933865344000 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 378063524790185 367497285120000 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [53, 59] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 3095571758695 3007995177600 [59] := branch (takeCase (fun _ => quick 34057201895401 (by decide)) (takeCase (fun _ => quick 593957821609259 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 164065303210835 159479448027200 [59] := branch (takeCase (fun _ => quick 1485936375215717 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [53, 59] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 71198150449985 69183899366400 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [53, 59] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [53, 59] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 53, 59] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 4834048115 4700747520 [59] := branch (takeCase (fun _ => quick 8426418053 (by decide)) (takeCase (fun _ => quick 1834868479807 (by decide)) (takeCase (fun _ => quick 126960843348173 (by decide)) (takeCase (fun _ => quick 5810477195876503 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 256204550095 249226669440 [59] := branch (takeCase (fun _ => quick 134736364561 (by decide)) (takeCase (fun _ => quick 12880966205987 (by decide)) (takeCase (fun _ => quick 3629435116106041 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 13578841155035 13209100531200 [59] := branch (takeCase (fun _ => quick 117032470711277 (by decide)) (takeCase (fun _ => quick 16983766208503 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 719678581216855 700082415204480 [59] := branch (takeCase (fun _ => quick 7570387443885529 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [53, 59] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 111183106645 108313057440 [59] := branch (takeCase (fun _ => quick 716310651331 (by decide)) (takeCase (fun _ => quick 56541276280793 (by decide)) (takeCase (fun _ => quick 3330715401233851 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 5892704652185 5742597841680 [59] := branch (takeCase (fun _ => quick 67920125525207 (by decide)) (takeCase (fun _ => quick 1798837376647765 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 312313346565805 304359691406400 [59] := branch (takeCase (fun _ => quick 1199363348927899 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [53, 59] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 2557211452835 2491396185600 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 135532207000255 132090134803200 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [53, 59] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 58815863415205 57302308133280 [59] := branch (takeCase (fun _ => quick 342234212200339 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [53, 59] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5_1 : certified 1352764858549715 1317953282929920 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [53, 59] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [53, 59] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 53, 59] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 91846914185 89326540800 [59] := branch (takeCase (fun _ => quick 263833411847 (by decide)) (takeCase (fun _ => quick 40639569365413 (by decide)) (takeCase (fun _ => quick 3138132756547487 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 4867886451805 4735960857600 [59] := branch (takeCase (fun _ => quick 42053995748299 (by decide)) (takeCase (fun _ => quick 2083010416995761 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 257997981945665 251007579648000 [59] := branch (takeCase (fun _ => quick 2926788623453183 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [53, 59] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 2112479026255 2058232377600 [59] := branch (takeCase (fun _ => quick 24467524383889 (by decide)) (takeCase (fun _ => quick 699816019829411 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 111961388391515 109124431427200 [59] := branch (takeCase (fun _ => quick 230698890824813 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [53, 59] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 48587017603865 47343066624000 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [53, 59] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_4_1 : certified 1117501404888895 1088894254291200 [59] := branch (takeCase (fun _ => quick 6319983865779841 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [53, 59] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [53, 59] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 53, 59] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1745091369515 1697216613120 [59] := branch (takeCase (fun _ => quick 230615170493 (by decide)) (takeCase (fun _ => quick 633813631390567 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 92489842584295 89983910432640 [59] := branch (takeCase (fun _ => quick 586173867537001 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [53, 59] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 40137101498845 39106699460640 [59] := branch (takeCase (fun _ => quick 283223825057611 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [53, 59] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_3_1 : certified 923153334473435 899524804953600 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [53, 59] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [53, 59] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 53, 59] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 33156736020785 32247127987200 [59] := branch (takeCase (fun _ => quick 14044272242927 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [53, 59] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_2_1 : certified 762604928478055 743027574038400 [59] := branch (takeCase (fun _ => quick 6746569590550249 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [53, 59] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [53, 59] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 53, 59] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 629977984394915 612695444094720 [59] := branch (takeCase (fun _ => quick 5476002596908853 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [53, 59] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [53, 59] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 53, 59] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [53, 59] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 53, 59] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [53, 59] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 53, 59] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [53, 59] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 53, 59] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 53, 59] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 3307506605 3207962880 [59] := branch (takeCase (fun _ => quick 19996595099 (by decide)) (takeCase (fun _ => quick 691638614305 (by decide)) (takeCase (fun _ => quick 91677804808019 (by decide)) (takeCase (fun _ => quick 2964796651205065 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 175297850065 170081439360 [59] := branch (takeCase (fun _ => quick 143410741903 (by decide)) (takeCase (fun _ => quick 35755855433021 (by decide)) (takeCase (fun _ => quick 849394860111463 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 9290786053445 9014375692800 [59] := branch (takeCase (fun _ => quick 16560098508851 (by decide)) (takeCase (fun _ => quick 498852048461929 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 492411660832585 477761971125120 [59] := branch (takeCase (fun _ => quick 5141201140447687 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [53, 59] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 76072651915 73916811360 [59] := branch (takeCase (fun _ => quick 657595209373 (by decide)) (takeCase (fun _ => quick 17628904462343 (by decide)) (takeCase (fun _ => quick 1705730518711333 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 4031850551495 3918959831920 [59] := branch (takeCase (fun _ => quick 38733039507401 (by decide)) (takeCase (fun _ => quick 191396916827947 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 213688079229235 207706239921600 [59] := branch (takeCase (fun _ => quick 1097142439092037 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [53, 59] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1749670994045 1700220326400 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 92732562684385 90143162860800 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [53, 59] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 40242432863035 39105201172320 [59] := branch (takeCase (fun _ => quick 305549204213197 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [53, 59] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_5_1 : certified 925575955849805 899419760628480 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [53, 59] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [53, 59] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 53, 59] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 62842625495 61111692864 [59] := branch (takeCase (fun _ => quick 27290211929 (by decide)) (takeCase (fun _ => quick 21140965111291 (by decide)) (takeCase (fun _ => quick 693375276434369 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 3330659151235 3240051419808 [59] := branch (takeCase (fun _ => quick 22426071972373 (by decide)) (takeCase (fun _ => quick 6705968554899119 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 176524935015455 171723856947840 [59] := branch (takeCase (fun _ => quick 2002632316924769 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [53, 59] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1445380386385 1408115256408 [59] := branch (takeCase (fun _ => quick 314716085647 (by decide)) (takeCase (fun _ => quick 3167286140317541 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 76605160478405 74656184798076 [59] := branch (takeCase (fun _ => quick 335686445453747 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [53, 59] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 33243748886855 32389197217920 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [53, 59] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_4_1 : certified 764606224397665 744954082332696 [59] := branch (takeCase (fun _ => quick 8782644372504895 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [53, 59] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [53, 59] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 53, 59] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 1194009884405 1161282562560 [59] := branch (takeCase (fun _ => quick 5494042834019 (by decide)) (takeCase (fun _ => quick 203608872596473 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 63282523873465 61569481048320 [59] := branch (takeCase (fun _ => quick 679719326738743 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [53, 59] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_2_1 : certified 27462227341315 26757885712320 [59] := branch (takeCase (fun _ => quick 8746528461973 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 1455498049089695 1418663459155040 [59] := branch (takeCase (fun _ => quick 10618165287537761 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [53, 59] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 631631228850245 615479758156800 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [53, 59] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [53, 59] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 53, 59] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 22686187803695 22064529086784 [59] := branch (takeCase (fun _ => quick 97736604354161 (by decide)) (takeCase (fun _ => quick 46076507011583107 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 1202367953595835 1169828643990048 [59] := branch (takeCase (fun _ => quick 1487892433713229 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [53, 59] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 521782319484985 508403524374648 [59] := branch (takeCase (fun _ => quick 4142307948704215 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [53, 59] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [53, 59] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 53, 59] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 431037568270205 419226213047040 [59] := branch (takeCase (fun _ => quick 1399346648675819 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [53, 59] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [53, 59] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 53, 59] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [53, 59] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [53, 59] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 53, 59] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [53, 59] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [53, 59] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 53, 59] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [53, 59] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 53, 59] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 53, 59] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 42997585865 41703621120 [59] := branch (takeCase (fun _ => quick 309401859143 (by decide)) (takeCase (fun _ => quick 19623758419813 (by decide)) (takeCase (fun _ => quick 54591985884383 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 2278872050845 2211064208640 [59] := branch (takeCase (fun _ => quick 10286960668171 (by decide)) (takeCase (fun _ => quick 353907152983409 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 120780218694785 117187175347200 [59] := branch (takeCase (fun _ => quick 98581591288127 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [53, 59] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 988944474895 960920936640 [59] := branch (takeCase (fun _ => quick 4793049875281 (by decide)) (takeCase (fun _ => quick 73619377338851 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 52414057169435 50946604474080 [59] := branch (takeCase (fun _ => quick 421703057518637 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [53, 59] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_3_1 : certified 22745722922585 22102919193600 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 1205523314897005 1171864030579200 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [53, 59] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 523151627219455 508368879103680 [59] := branch (takeCase (fun _ => quick 2085579560609089 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [53, 59] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [53, 59] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 53, 59] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 816954131435 794453982336 [59] := branch (takeCase (fun _ => quick 5061544492925 (by decide)) (takeCase (fun _ => quick 1519728138559399 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 43298568966055 42120773174592 [59] := branch (takeCase (fun _ => quick 216923144748073 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [53, 59] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_2_1 : certified 18789945023005 18305543842992 [59] := branch (takeCase (fun _ => quick 113377947418507 (by decide)) (takeCase (fun _ => quick 60615300485731841 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 995867086219265 970532815231224 [59] := branch (takeCase (fun _ => quick 6232317843130943 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [53, 59] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 432168735529115 421060610638080 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [53, 59] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [53, 59] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 53, 59] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 15522128497265 15096710845440 [59] := branch (takeCase (fun _ => quick 98578513506863 (by decide)) (takeCase (fun _ => quick 8668308703947421 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 822672810355045 800405243527680 [59] := branch (takeCase (fun _ => quick 6916849823522131 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [53, 59] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 357008955437095 347853379063680 [59] := branch (takeCase (fun _ => quick 3205773289658281 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [53, 59] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [53, 59] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [53, 59] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 53, 59] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 294920441448035 286839591244416 [59] := branch (takeCase (fun _ => quick 2116378849844981 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [53, 59] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [53, 59] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [53, 59] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 53, 59] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [53, 59] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [53, 59] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 53, 59] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [53, 59] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [53, 59] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 53, 59] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [53, 59] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 53, 59] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 53, 59] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 558968616245 542147178240 [59] := branch (takeCase (fun _ => quick 5858298416291 (by decide)) (takeCase (fun _ => quick 375241249303993 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 29625336660985 28743840209280 [59] := branch (takeCase (fun _ => quick 309845922664567 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [53, 59] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 12856278173635 12491974565280 [59] := branch (takeCase (fun _ => quick 130016457157717 (by decide)) (takeCase (fun _ => quick 4392772790211119 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 681382743202655 662305984822160 [59] := branch (takeCase (fun _ => quick 1348810399403489 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [53, 59] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 295694397993605 287338004467200 [59] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [53, 59] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [53, 59] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [53, 59] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 53, 59] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 10620403708655 10327903745472 [59] := branch (takeCase (fun _ => quick 118764636534833 (by decide)) (takeCase (fun _ => quick 8451463568249539 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 562881396558715 547570155986784 [59] := branch (takeCase (fun _ => quick 6090637533208717 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [53, 59] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 244269285299065 237972115468584 [59] := branch (takeCase (fun _ => quick 1991488993679575 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [53, 59] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [53, 59] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [53, 59] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 53, 59] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 201787670464445 196257278522880 [59] := branch (takeCase (fun _ => quick 1313892643821611 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [53, 59] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [53, 59] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [53, 59] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 53, 59] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [53, 59] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 53, 59] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [53, 59] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 53, 59] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [53, 59] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 53, 59] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 53, 59] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 7266592011185 7047913420800 [59] := branch (takeCase (fun _ => quick 33353700590447 (by decide)) (takeCase (fun _ => quick 2484847287247453 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 385129376592805 373669928217600 [59] := branch (takeCase (fun _ => quick 4483545515729299 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [53, 59] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 167131616257255 162395671737600 [59] := branch (takeCase (fun _ => quick 226830174851689 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [53, 59] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [53, 59] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 53, 59] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 138065248212515 134262750666240 [59] := branch (takeCase (fun _ => quick 120160403395253 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [53, 59] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [53, 59] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 53, 59] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [53, 59] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 53, 59] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [53, 59] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 53, 59] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [53, 59] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 53, 59] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 53, 59] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 94465696145405 91622874574080 [59] := branch (takeCase (fun _ => quick 468883009362539 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [53, 59] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [53, 59] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 53, 59] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [53, 59] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 53, 59] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [53, 59] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 53, 59] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [53, 59] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 53, 59] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 53, 59] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 1228054049890265 1191097369566720 [59] := branch (takeCase (fun _ => quick 2125692114131543 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [53, 59] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [53, 59] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 53, 59] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [53, 59] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 53, 59] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [53, 59] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 53, 59] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 53, 59] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [53, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [53, 59] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 53, 59] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [53, 59] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 53, 59] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 53, 59] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [53, 59] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 53, 59] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [53, 59] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 53, 59] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 53, 59] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [53, 59] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 53, 59] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 53, 59] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 53, 59] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 53, 59] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 53, 59] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 53, 59] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 53, 57, 59, 65, 69, 95, 115, 159, 177, 195, 247, 265, 285, 295, 299, 345, 437, 689, 741, 767, 795, 885, 897, 1007, 1121, 1219, 1235, 1311, 1357, 1495, 2067, 2185, 2301, 3021, 3127, 3363, 3445, 3657, 3705, 3835, 4071, 4485, 5035, 5605, 5681, 6095, 6555, 6785, 9381, 10335, 11505, 13091, 14573, 15105, 15635, 15847, 16815, 17043, 17641, 18285, 20355, 23161, 25783, 28405, 39273, 40651, 43719, 46905, 47541, 52923, 59413, 65455, 69483, 71921, 72865, 77349, 79235, 85215, 88205, 115805, 121953, 128915, 178239, 196365, 203255, 215763, 218595, 237705, 264615, 297065, 301093, 335179, 347415, 359605, 386745, 609765, 772369, 891195, 903279, 934973, 1005537, 1078815, 1366499, 1505465, 1675895, 2317107, 2804919, 3861845, 4099497, 4516395, 4674865, 5027685, 6832495, 11585535, 14024595, 17764487, 20497485, 53293461, 88822435]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 266467305 53 50 256079895 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 61 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*53^g*59^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*53^g*59^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 53 g*geomSum 59 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 266467305 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 53)) (Nat.le_self_pow hh.ne' 59))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 61^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 61^8 ≤ m := by
      rw [show 61^8=61^7*61 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 266467305*61^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 61 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 61) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=53) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*53^g*59^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*53^g) (59^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (53^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 53),
      sigSum (by norm_num : Nat.Prime 59)]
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
  have lim : 3*N*61^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 266467305 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*53^(g-1)*59^(h-1)*m
  have en : 3*N*m = 266467305*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 59) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (53293461*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 266467305*M = 53293461*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (53293461*M) := (show Odd 53293461 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 53 by decide).pow).mul (show Odd 59 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (53, 1, false), (59, 1, false)] 61 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*53^e5*59^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := caseK
