import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private lemma z_1_1_1_1_11_45 : safe 67496455 66232320 1 45 31 :=
  scan_sound 67496455 66232320 1 45 [(3,0),(0,0),(7,0),(3,0),(461459623,130),(5,0),(3,0),(782289289,106),(155,0),(3,0),(5,0),(365430641,82),(3,0),(173198677,73),(129258491,69),(3,0),(7,0),(694908029,59),(3,0),(146242753,53),(5,0),(3,0),(692735179,47),(7,0),(3,0),(5,0),(1207248755,40),(3,0),(822111127,36),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 67496455 66232320 1 := block (n:=31) z_1_1_1_1_11_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_45 : safe 67496455 66232320 2 45 31 :=
  scan_sound 67496455 66232320 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(5199586571,0),(65,0),(3,0),(5,0),(155,0),(3,0),(34679443331,0),(66955024931,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(36932227523,0),(7,0),(3,0),(5,0),(114011105363,0),(3,0),(125453203019,0),(130584246851,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 67496455 66232320 2 := block (n:=31) z_1_1_1_1_12_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_45 : safe 67496455 66232320 3 45 31 :=
  scan_sound 67496455 66232320 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(748104724849,0),(155,0),(3,0),(5,0),(1009118860457,0),(3,0),(2871577424101,0),(2665,0),(3,0),(7,0),(3295547498909,0),(3,0),(65,0),(5,0),(3,0),(6295275609979,0),(7,0),(3,0),(5,0),(747187410227,0),(3,0),(6302517623023,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 67496455 66232320 3 := block (n:=31) z_1_1_1_1_13_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_45 : safe 67496455 66232320 4 45 31 :=
  scan_sound 67496455 66232320 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(205,0),(102736927879331,0),(3,0),(5,0),(53711053688483,0),(3,0),(28739949135731,0),(232549706517683,0),(3,0),(7,0),(125848110200915,0),(3,0),(116067957404771,0),(5,0),(3,0),(415722579526643,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(572482517673203,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 67496455 66232320 4 := block (n:=31) z_1_1_1_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_45 : safe 67496455 66232320 5 45 31 :=
  scan_sound 67496455 66232320 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(7733549115586969,0),(2015,0),(3,0),(5,0),(155,0),(3,0),(5902290464440693,0),(9179944566897947,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(21852150850288939,0),(7,0),(3,0),(5,0),(114498127042081523,0),(3,0),(65,0),(1235,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 67496455 66232320 5 := block (n:=31) z_1_1_1_1_15_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_45 : safe 67496455 66232320 6 45 11 :=
  scan_sound 67496455 66232320 6 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(215,0),(647426095197092555,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 67496455 66232320 6 := block (n:=11) z_1_1_1_1_16_45 (by decide)
private lemma row_1_1_1_1_1 : certified 67496455 66232320 [] := by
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
private lemma z_1_1_1_1_21_45 : safe 2902347565 2849495040 1 45 33 :=
  scan_sound 2902347565 2849495040 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13351472923,0),(155,0),(3,0),(5,0),(15874149587,0),(3,0),(4159776895,0),(9167094641,0),(3,0),(7,0),(24399176183,0),(3,0),(23250777283,0),(5,0),(3,0),(33055675873,0),(7,0),(3,0),(5,0),(17920911833,0),(3,0),(54079688773,0),(65,0),(3,0),(4485901291,0),(49158962813,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 2902347565 2849495040 1 := block (n:=33) z_1_1_1_1_21_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_45 : safe 2902347565 2849495040 2 45 33 :=
  scan_sound 2902347565 2849495040 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(154746201761,0),(65,0),(3,0),(5,0),(155,0),(3,0),(1952315867657,0),(1491036029417,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(1225359724745,0),(7,0),(3,0),(5,0),(689897682041,0),(3,0),(1792788826721,0),(1940189733449,0),(3,0),(65,0),(6100378102865,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 2902347565 2849495040 2 := block (n:=33) z_1_1_1_1_22_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_45 : safe 2902347565 2849495040 3 45 33 :=
  scan_sound 2902347565 2849495040 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(111111843113683,0),(155,0),(3,0),(5,0),(170222175666299,0),(3,0),(15954577357615,0),(2665,0),(3,0),(7,0),(255929881508183,0),(3,0),(65,0),(5,0),(3,0),(43365306869233,0),(7,0),(3,0),(5,0),(61612014187289,0),(3,0),(130937359877197,0),(65,0),(3,0),(99418827084739,0),(65,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 2902347565 2849495040 3 := block (n:=33) z_1_1_1_1_23_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_45 : safe 2902347565 2849495040 4 45 33 :=
  scan_sound 2902347565 2849495040 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(205,0),(3499400943195497,0),(3,0),(5,0),(7728777425620841,0),(3,0),(6566578198278617,0),(15691026059874713,0),(3,0),(7,0),(20303440231926905,0),(3,0),(5742708994957481,0),(5,0),(3,0),(20958737180471129,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(56200481850038873,0),(3,0),(33393439209304073,0),(155,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 2902347565 2849495040 4 := block (n:=33) z_1_1_1_1_24_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_45 : safe 2902347565 2849495040 5 45 13 :=
  scan_sound 2902347565 2849495040 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(85980106513639243,0),(2015,0),(3,0),(5,0),(155,0),(3,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 2902347565 2849495040 5 := block (n:=13) z_1_1_1_1_25_45 (by decide)
private lemma b_1_1_1_1_26 : barrier 2902347565 2849495040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 2902347565 2849495040 [] := by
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

private lemma row_1_1_1_1 : certified 1569685 1505280 [43] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 10296810539 (by decide)) (takeCase (fun _ => quick 473151745025 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1471701129992969 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_45 : safe 2767354655 2717102080 1 45 33 :=
  scan_sound 2767354655 2717102080 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(23192545889,0),(155,0),(3,0),(5,0),(13675140617,0),(3,0),(28089866573,0),(5002823555,0),(3,0),(7,0),(26400951349,0),(3,0),(40999111385,0),(5,0),(3,0),(26365359059,0),(7,0),(3,0),(5,0),(41356258875,0),(3,0),(49317021119,0),(65,0),(3,0),(49903519697,0),(34141014759,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2767354655 2717102080 1 := block (n:=33) z_1_1_1_2_11_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_45 : safe 2767354655 2717102080 2 45 33 :=
  scan_sound 2767354655 2717102080 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(96716665363,0),(65,0),(3,0),(5,0),(155,0),(3,0),(2310560012235,0),(2551077511531,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(1550387712011,0),(7,0),(3,0),(5,0),(2147390780443,0),(3,0),(3703667065171,0),(2491955561611,0),(3,0),(65,0),(3532695489571,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2767354655 2717102080 2 := block (n:=33) z_1_1_1_2_12_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_45 : safe 2767354655 2717102080 3 45 33 :=
  scan_sound 2767354655 2717102080 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11890001653769,0),(155,0),(3,0),(5,0),(46615186915457,0),(3,0),(119546826805853,0),(2665,0),(3,0),(7,0),(161331339981909,0),(3,0),(65,0),(5,0),(3,0),(26397306242819,0),(7,0),(3,0),(5,0),(89982536361467,0),(3,0),(454652160930647,0),(65,0),(3,0),(469282910836697,0),(65,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2767354655 2717102080 3 := block (n:=33) z_1_1_1_2_13_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_45 : safe 2767354655 2717102080 4 45 33 :=
  scan_sound 2767354655 2717102080 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(205,0),(7536372891763691,0),(3,0),(5,0),(9874763773624811,0),(3,0),(9097402160696891,0),(7967915067236731,0),(3,0),(7,0),(14045578511184923,0),(3,0),(6891879157965227,0),(5,0),(3,0),(6078553257408187,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(22736616578322363,0),(3,0),(53515166154824139,0),(155,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2767354655 2717102080 4 := block (n:=33) z_1_1_1_2_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_45 : safe 2767354655 2717102080 5 45 13 :=
  scan_sound 2767354655 2717102080 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(197115908379843569,0),(2015,0),(3,0),(5,0),(155,0),(3,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 2767354655 2717102080 5 := block (n:=13) z_1_1_1_2_15_45 (by decide)
private lemma b_1_1_1_2_16 : barrier 2767354655 2717102080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2767354655 2717102080 [] := by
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

private lemma row_1_1_1_2 : certified 64357085 61752320 [43] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 9329550481 (by decide)) (takeCase (fun _ => quick 683842147379 (by decide)) (takeCase (fun _ => quick 37008062480409 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 2638640485 2531880960 [43] := branch (takeCase (fun _ => quick 882401507 (by decide)) (takeCase (fun _ => quick 920836185641 (by decide)) (takeCase (fun _ => quick 30057212833019 (by decide)) (takeCase (fun _ => quick 979417750875761 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 108184259885 103807155200 [43] := branch (takeCase (fun _ => quick 183973575211 (by decide)) (takeCase (fun _ => quick 9878511622657 (by decide)) (takeCase (fun _ => quick 1302476975741059 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 4435554655285 4256093399040 [43] := branch (takeCase (fun _ => quick 5619026473523 (by decide)) (takeCase (fun _ => quick 1302099339475481 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 181857740866685 174499829396480 [43] := branch (takeCase (fun _ => quick 215 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 38285 35840 [41, 43] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_45 : safe 2092390105 2055271680 1 45 34 :=
  scan_sound 2092390105 2055271680 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(12958965079,0),(155,0),(3,0),(5,0),(4368485999,0),(3,0),(13478202379,0),(11689954469,0),(3,0),(7,0),(11239180259,0),(3,0),(27575523103,0),(5,0),(3,0),(27711729109,0),(7,0),(3,0),(5,0),(5737994285,0),(3,0),(1929283465,0),(65,0),(3,0),(35496821863,0),(12444928289,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 2092390105 2055271680 1 := block (n:=34) z_1_1_2_1_11_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_45 : safe 2092390105 2055271680 2 45 34 :=
  scan_sound 2092390105 2055271680 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(812128594325,0),(65,0),(3,0),(5,0),(155,0),(3,0),(720194924573,0),(106702041725,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(138651935453,0),(7,0),(3,0),(5,0),(548926872653,0),(3,0),(309884883797,0),(228663806045,0),(3,0),(65,0),(970240118021,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 2092390105 2055271680 2 := block (n:=34) z_1_1_2_1_12_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_45 : safe 2092390105 2055271680 3 45 34 :=
  scan_sound 2092390105 2055271680 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(6510346298479,0),(155,0),(3,0),(5,0),(7811518976567,0),(3,0),(89903465803387,0),(2665,0),(3,0),(7,0),(142230171252419,0),(3,0),(65,0),(5,0),(3,0),(112822593069349,0),(7,0),(3,0),(5,0),(309527628955757,0),(3,0),(213387873527089,0),(65,0),(3,0),(414420350286367,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 2092390105 2055271680 3 := block (n:=34) z_1_1_2_1_13_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_45 : safe 2092390105 2055271680 4 45 34 :=
  scan_sound 2092390105 2055271680 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(205,0),(3001419537922301,0),(3,0),(5,0),(5992148863014653,0),(3,0),(7847477050535981,0),(2819564636993261,0),(3,0),(7,0),(9980742982288973,0),(3,0),(1162208406107453,0),(5,0),(3,0),(6998848294956461,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(46522578690768557,0),(3,0),(23915868284276765,0),(155,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 2092390105 2055271680 4 := block (n:=34) z_1_1_2_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_45 : safe 2092390105 2055271680 5 45 15 :=
  scan_sound 2092390105 2055271680 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(71714102789735239,0),(2015,0),(3,0),(5,0),(155,0),(3,0),(714911355265285099,0),(681477450672312197,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 2092390105 2055271680 5 := block (n:=15) z_1_1_2_1_15_45 (by decide)
private lemma b_1_1_2_1_16 : barrier 2092390105 2055271680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 2092390105 2055271680 [] := by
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

private lemma row_1_1_2_1 : certified 48660235 46710720 [43] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 9065336999 (by decide)) (takeCase (fun _ => quick 246750436469 (by decide)) (takeCase (fun _ => quick 1230482163167 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_45 : safe 85787994305 84315073920 1 45 36 :=
  scan_sound 85787994305 84315073920 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(363218328959,0),(155,0),(3,0),(5,0),(680264456407,0),(3,0),(558337146131,0),(668704348189,0),(3,0),(7,0),(390799616299,0),(3,0),(1140756838919,0),(5,0),(3,0),(462467513549,0),(7,0),(3,0),(5,0),(849551988325,0),(3,0),(377467980641,0),(65,0),(3,0),(35746672655,0),(535411777849,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 85787994305 84315073920 1 := block (n:=36) z_1_1_2_2_11_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_45 : safe 85787994305 84315073920 2 45 36 :=
  scan_sound 85787994305 84315073920 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(40563707495053,0),(65,0),(3,0),(5,0),(155,0),(3,0),(20756497305301,0),(14327707886773,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(45808365442837,0),(7,0),(3,0),(5,0),(37254116405893,0),(3,0),(22351238948557,0),(45333251338645,0),(3,0),(65,0),(103643299124989,0),(3,0),(65,0),(5,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 85787994305 84315073920 2 := block (n:=36) z_1_1_2_2_12_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_45 : safe 85787994305 84315073920 3 45 36 :=
  scan_sound 85787994305 84315073920 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(1801092159681239,0),(155,0),(3,0),(5,0),(4126852304068447,0),(3,0),(2857179658374659,0),(2665,0),(3,0),(7,0),(1256152161959179,0),(3,0),(65,0),(5,0),(3,0),(8478226942715549,0),(7,0),(3,0),(5,0),(7693653701566117,0),(3,0),(6092494786730441,0),(65,0),(3,0),(8499058449537287,0),(65,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 85787994305 84315073920 3 := block (n:=36) z_1_1_2_2_13_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_45 : safe 85787994305 84315073920 4 45 19 :=
  scan_sound 85787994305 84315073920 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(205,0),(76406672472965941,0),(3,0),(5,0),(192794453386887349,0),(3,0),(276074690231075941,0),(82022713730409253,0),(3,0),(7,0),(340710653902585093,0),(3,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 85787994305 84315073920 4 := block (n:=19) z_1_1_2_2_14_45 (by decide)
private lemma b_1_1_2_2_15 : barrier 85787994305 84315073920 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 85787994305 84315073920 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 85787994305 84315073920 [] := by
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

private lemma row_1_1_2_2 : certified 1995069635 1916251680 [43] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 349837547887 (by decide)) (takeCase (fun _ => quick 3069459225709 (by decide)) (takeCase (fun _ => quick 185440443590215 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 81797855035 78567431040 [43] := branch (takeCase (fun _ => quick 599671800509 (by decide)) (takeCase (fun _ => quick 28240848534071 (by decide)) (takeCase (fun _ => quick 375721966218149 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 3353712056435 3221265784800 [43] := branch (takeCase (fun _ => quick 12752616135541 (by decide)) (takeCase (fun _ => quick 518605728558367 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 137502194313835 132071898288960 [43] := branch (takeCase (fun _ => quick 1025285380410989 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 1186835 1112160 [41, 43] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_3_1 : certified 1508467285 1448079360 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 61847158685 59405731840 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 2535733506085 2435669483520 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 103965073749485 99862483302400 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 36791885 34478080 [41, 43] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 46762485835 44890507200 [43] := branch (takeCase (fun _ => quick 2724947021 (by decide)) (takeCase (fun _ => quick 5044086035687 (by decide)) (takeCase (fun _ => quick 238820801621429 (by decide)) (takeCase (fun _ => quick 25342489099439903 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_4_2 : certified 1917261919235 1841579616800 [43] := branch (takeCase (fun _ => quick 8296979220741 (by decide)) (takeCase (fun _ => quick 346281438664687 (by decide)) (takeCase (fun _ => quick 27769249064938669 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3 : certified 78607738688635 75505833110400 [43] := branch (takeCase (fun _ => quick 307175749512701 (by decide)) (takeCase (fun _ => quick 641041430287607 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 3222917286234035 3095740226348000 [43] := branch (takeCase (fun _ => quick 14684620646754101 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 1140548435 1068821600 [41, 43] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 1449637060885 1391605770240 [43] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 59435119496285 57088970050560 [43] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 2436839899347685 2340680905543680 [43] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 35357001485 33133470720 [41, 43] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 44938748887435 43139778924480 [43] := branch (takeCase (fun _ => quick 85788027368333 (by decide)) (takeCase (fun _ => quick 388647879647975 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 1842488704384835 1769758073497120 [43] := branch (takeCase (fun _ => quick 2043099966340549 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 1096067046035 1027137593440 [41, 43] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 1393101215510485 1337333146705920 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 33978078427085 31841265397760 [41, 43] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 1053320431239635 987079227331680 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 32652933368428685 30599456047283200 [41, 43] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [31, 41, 43] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_45 : safe 1282432645 1261725696 1 45 40 :=
  scan_sound 1282432645 1261725696 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(31,0),(3,0),(5,0),(28630201067,0),(3,0),(72368273911,0),(76504086905,0),(3,0),(7,0),(11632110383,0),(3,0),(31441556059,0),(5,0),(3,0),(7716620137,0),(7,0),(3,0),(5,0),(60957185825,0),(3,0),(88649563885,0),(13,0),(3,0),(109573416643,0),(20422793957,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1282432645 1261725696 1 := block (n:=40) z_1_2_1_1_11_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_45 : safe 1282432645 1261725696 2 45 40 :=
  scan_sound 1282432645 1261725696 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(31,0),(3,0),(630993580241,0),(243662297009,0),(3,0),(7,0),(43,0),(3,0),(19,0),(5,0),(3,0),(6065996019089,0),(7,0),(3,0),(5,0),(8796534490817,0),(3,0),(5156863559657,0),(13002783474449,0),(3,0),(13,0),(5261907630425,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1282432645 1261725696 2 := block (n:=40) z_1_2_1_1_12_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_45 : safe 1282432645 1261725696 3 45 40 :=
  scan_sound 1282432645 1261725696 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(34728609007571,0),(3,0),(6478483479079,0),(2665,0),(3,0),(7,0),(156042620303,0),(3,0),(65,0),(5,0),(3,0),(149379882991609,0),(7,0),(3,0),(5,0),(215870116936289,0),(3,0),(621714501605173,0),(65,0),(3,0),(1382109342043,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1282432645 1261725696 3 := block (n:=40) z_1_2_1_1_13_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_45 : safe 1282432645 1261725696 4 45 40 :=
  scan_sound 1282432645 1261725696 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13469596615065905,0),(3,0),(5649379444954913,0),(30559444284923105,0),(3,0),(7,0),(46439327492376257,0),(3,0),(23390922646699121,0),(5,0),(3,0),(23811863735316641,0),(7,0),(3,0),(5,0),(31,0),(3,0),(155,0),(57081334213092257,0),(3,0),(19458176397362897,0),(31,0),(3,0),(61056163497374657,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1282432645 1261725696 4 := block (n:=40) z_1_2_1_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_45 : safe 1282432645 1261725696 5 45 18 :=
  scan_sound 1282432645 1261725696 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(31,0),(3,0),(637276994850404695,0),(544506440801472473,0),(3,0),(7,0),(215,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1282432645 1261725696 5 := block (n:=18) z_1_2_1_1_15_45 (by decide)
private lemma b_1_2_1_1_16 : barrier 1282432645 1261725696 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1282432645 1261725696 [] := by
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

private lemma row_1_2_1_1 : certified 29824015 28675584 [43] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 43102045955 (by decide)) (takeCase (fun _ => quick 411081229961 (by decide)) (takeCase (fun _ => quick 91771045376027 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 1222784615 1176381696 [43] := branch (takeCase (fun _ => quick 15753494425 (by decide)) (takeCase (fun _ => quick 311806574923 (by decide)) (takeCase (fun _ => quick 943432284001 (by decide)) (takeCase (fun _ => quick 1050822428043427 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 50134169215 48232332288 [43] := branch (takeCase (fun _ => quick 1325152982513 (by decide)) (takeCase (fun _ => quick 82699913370707 (by decide)) (takeCase (fun _ => quick 422124454374521 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 2055500937815 1977526306560 [43] := branch (takeCase (fun _ => quick 7639836539017 (by decide)) (takeCase (fun _ => quick 376468734466843 (by decide)) (takeCase (fun _ => quick 30208019204164561 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_5 : certified 84275538450415 81078579251712 [43] := branch (takeCase (fun _ => quick 2952232517843297 (by decide)) (takeCase (fun _ => quick 87654263193932963 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_6 : certified 3455297076467015 3324221750002944 [43] := branch (takeCase (fun _ => quick 43 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 727415 682752 [41, 43] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_2_2_1 : certified 924544465 889839216 [43] := branch (takeCase (fun _ => quick 3781558943 (by decide)) (takeCase (fun _ => quick 1019905766573 (by decide)) (takeCase (fun _ => quick 921525119831 (by decide)) (takeCase (fun _ => quick 879075774824885 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_2_2 : certified 37906323065 36504594504 [43] := branch (takeCase (fun _ => quick 1561889244103 (by decide)) (takeCase (fun _ => quick 11149000727941 (by decide)) (takeCase (fun _ => quick 153763645808191 (by decide)) (takeCase (fun _ => quick 93081901769812213 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_3 : certified 1554159245665 1496709561312 [43] := branch (takeCase (fun _ => quick 20946211816559 (by decide)) (takeCase (fun _ => quick 426144359002349 (by decide)) (takeCase (fun _ => quick 18694310389362791 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_4 : certified 63720529072265 61365113200440 [43] := branch (takeCase (fun _ => quick 260122109048983 (by decide)) (takeCase (fun _ => quick 10364765878738669 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5 : certified 2612541691962865 2515969662404688 [43] := branch (takeCase (fun _ => quick 73702813796399999 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 22549865 21186648 [41, 43] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 28660878415 27585911808 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_2 : certified 1175096015015 1131679191552 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 48178936615615 46399503661056 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 1975336401240215 1902380306910720 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 699045815 656807424 [41, 43] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 888487230865 855164162160 [43] := branch (takeCase (fun _ => quick 6080586245087 (by decide)) (takeCase (fun _ => quick 66995358924701 (by decide)) (takeCase (fun _ => quick 6518768088931991 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 36427976465465 35082091700040 [43] := branch (takeCase (fun _ => quick 258792856810183 (by decide)) (takeCase (fun _ => quick 9227060689976797 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 1493547035084065 1438386120753120 [43] := branch (takeCase (fun _ => quick 11712259132985135 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 21670420265 20361051480 [41, 43] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 27543104156815 26510089923072 [43] := branch (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 1129267270429415 1087544879463168 [43] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 671783028215 631192617216 [41, 43] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 853836228861265 821812788511344 [43] := branch (takeCase (fun _ => quick 10699093406181791 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 20825273874665 19566971155032 [41, 43] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 645583490114615 606576105827328 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 20013088193553065 18803859280668504 [41, 43] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [31, 41, 43] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_45 : safe 24366220255 23976099840 1 45 40 :=
  scan_sound 24366220255 23976099840 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(41116568777,0),(3,0),(252761506573,0),(105132956099,0),(3,0),(7,0),(308259251189,0),(3,0),(117771230617,0),(5,0),(3,0),(261770027539,0),(7,0),(3,0),(5,0),(273104628347,0),(3,0),(225825940735,0),(65,0),(3,0),(170946942097,0),(430623549479,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 24366220255 23976099840 1 := block (n:=40) z_1_3_1_1_11_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_45 : safe 24366220255 23976099840 2 45 40 :=
  scan_sound 24366220255 23976099840 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(155,0),(3,0),(16803309256715,0),(25822517322155,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(30220639471691,0),(7,0),(3,0),(5,0),(32743539312731,0),(3,0),(48002910031763,0),(21403124874443,0),(3,0),(65,0),(5949143578211,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 24366220255 23976099840 2 := block (n:=40) z_1_3_1_1_12_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_45 : safe 24366220255 23976099840 3 45 40 :=
  scan_sound 24366220255 23976099840 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(1362857062732097,0),(3,0),(333159468419101,0),(2665,0),(3,0),(7,0),(1303097395340309,0),(3,0),(65,0),(5,0),(3,0),(2675600051542339,0),(7,0),(3,0),(5,0),(4092473035289147,0),(3,0),(2815341420807319,0),(65,0),(3,0),(636846134946457,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 24366220255 23976099840 3 := block (n:=40) z_1_3_1_1_13_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_45 : safe 24366220255 23976099840 4 45 31 :=
  scan_sound 24366220255 23976099840 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(70153531323712043,0),(3,0),(105766711208749691,0),(11078175853747643,0),(3,0),(7,0),(110127068052453467,0),(3,0),(113466485753561579,0),(5,0),(3,0),(208771369551106811,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(13463668066339835,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 24366220255 23976099840 4 := block (n:=31) z_1_3_1_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_15_45 : safe 24366220255 23976099840 5 45 2 :=
  scan_sound 24366220255 23976099840 5 45 [(3,0),(0,0)] (by decide)
private lemma b_1_3_1_1_15 : barrier 24366220255 23976099840 5 := block (n:=2) z_1_3_1_1_15_45 (by decide)
private lemma b_1_3_1_1_16 : barrier 24366220255 23976099840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 24366220255 23976099840 [] := by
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

private lemma row_1_3_1_1 : certified 566656285 544911360 [43] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 160393007441 (by decide)) (takeCase (fun _ => quick 2063756061299 (by decide)) (takeCase (fun _ => quick 331286595560153 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_2 : certified 23232907685 22354339840 [43] := branch (takeCase (fun _ => quick 98752060195 (by decide)) (takeCase (fun _ => quick 2813328801001 (by decide)) (takeCase (fun _ => quick 342027768756539 (by decide)) (takeCase (fun _ => quick 2951656575279921 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_3 : certified 952549215085 916540907520 [43] := branch (takeCase (fun _ => quick 1670426688107 (by decide)) (takeCase (fun _ => quick 83371599040193 (by decide)) (takeCase (fun _ => quick 13869313642678979 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4 : certified 39054517818485 37578190182400 [43] := branch (takeCase (fun _ => quick 226070984575091 (by decide)) (takeCase (fun _ => quick 2062969246233817 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 1601235230557885 1540705810452480 [43] := branch (takeCase (fun _ => quick 10621696739854139 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 13820885 12974080 [41, 43] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 17566344835 16909280640 [43] := branch (takeCase (fun _ => quick 107673512453 (by decide)) (takeCase (fun _ => quick 1667871558671 (by decide)) (takeCase (fun _ => quick 140359627299629 (by decide)) (takeCase (fun _ => quick 5711435037859463 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 720220138235 693683108160 [43] := branch (takeCase (fun _ => quick 1861696520317 (by decide)) (takeCase (fun _ => quick 224744999382775 (by decide)) (takeCase (fun _ => quick 11096916242663269 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 29529025667635 28441410036480 [43] := branch (takeCase (fun _ => quick 191554020169781 (by decide)) (takeCase (fun _ => quick 5409910079123231 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 1210690052373035 1166098214097600 [43] := branch (takeCase (fun _ => quick 3662862587359021 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 428447435 402601920 [41, 43] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 544556689885 524204728320 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 22326824285285 21504874926080 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 915399795696685 881712353034240 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 13281870485 12481064960 [41, 43] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 16881257386435 16250363606400 [43] := branch (takeCase (fun _ => quick 558092302661 (by decide)) (takeCase (fun _ => quick 3356657852194127 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 692131552843835 666651821281600 [43] := branch (takeCase (fun _ => quick 2596244177255101 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 411737985035 386913419200 [41, 43] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 523318978979485 503761288826880 [43] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 12763877536085 11994316400640 [41, 43] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 395680203618635 371823808825280 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 12266086312177685 11526538073989120 [41, 43] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [31, 41, 43] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (capEnd (by decide)))))))))

private lemma row_1_4_1_1 : certified 10766469415 10353391104 [43] := branch (takeCase (fun _ => quick 219911308889 (by decide)) (takeCase (fun _ => quick 4468388888459 (by decide)) (takeCase (fun _ => quick 148764406458401 (by decide)) (takeCase (fun _ => quick 26868677242790627 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 441425246015 424735544576 [43] := branch (takeCase (fun _ => quick 11791178319537 (by decide)) (takeCase (fun _ => quick 554070098151571 (by decide)) (takeCase (fun _ => quick 275055835402041 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 18098435086615 17414403836928 [43] := branch (takeCase (fun _ => quick 542454903646025 (by decide)) (takeCase (fun _ => quick 21957598967796827 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 742035838551215 713990803823360 [43] := branch (takeCase (fun _ => quick 5481807590577697 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 262596815 246509312 [41, 43] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 333760551865 321278667696 [43] := branch (takeCase (fun _ => quick 2114927448839 (by decide)) (takeCase (fun _ => quick 449181818604437 (by decide)) (takeCase (fun _ => quick 1309726907355071 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 13684182626465 13180074867624 [43] := branch (takeCase (fun _ => quick 364162929233647 (by decide)) (takeCase (fun _ => quick 6162337815035365 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 561051487685065 540390719064672 [43] := branch (takeCase (fun _ => quick 21489809573062679 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 8140501265 7649492088 [41, 43] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 10346577107815 9959962242048 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 424209661420415 408595593882112 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 252355539215 237141958144 [41, 43] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 320743890342265 308759153046960 [43] := branch (takeCase (fun _ => quick 2652875951580359 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 7823021715665 7351408405880 [41, 43] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 242513673185615 227893668285696 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 7517923868754065 7064703724559992 [41, 43] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [31, 41, 43] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (capEnd (by decide))))))))

private lemma row_1_5_1_1 : certified 204562918885 196714506240 [43] := branch (takeCase (fun _ => quick 393478202723 (by decide)) (takeCase (fun _ => quick 13170723550121 (by decide)) (takeCase (fun _ => quick 60891618964859 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 8387079674285 8069978434560 [43] := branch (takeCase (fun _ => quick 22532836813483 (by decide)) (takeCase (fun _ => quick 817093232688001 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 343870266645685 330873799495680 [43] := branch (takeCase (fun _ => quick 2290797649104563 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 4989339485 4683678720 [41, 43] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 6341450485435 6104297021760 [43] := branch (takeCase (fun _ => quick 35166685595453 (by decide)) (takeCase (fun _ => quick 1574108112998903 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 259999469902835 250421518297440 [43] := branch (takeCase (fun _ => quick 589757194861045 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 154669524035 145340405280 [41, 43] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 196584965048485 189239355002880 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 4794755245085 4505698928640 [41, 43] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 148637412597635 139676813152800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 4607759790526685 4329981354101760 [41, 43] := branch (capEnd (by decide))

private lemma row_1_5_6 : certified 142840553506327235 134229422123519520 [41, 43] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [31, 41, 43] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3886695458815 3737575693824 [43] := branch (takeCase (fun _ => quick 134549530003313 (by decide)) (takeCase (fun _ => quick 2447590482963155 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 159354513811415 153329593344256 [43] := branch (takeCase (fun _ => quick 2900410752128521 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 94797450215 88989897472 [41, 43] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 120487559223265 115981645748976 [43] := branch (takeCase (fun _ => quick 1075276310657903 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 2938720956665 2761467755928 [41, 43] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3_1 : certified 3735114335921215 3595547817458688 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3 : certified 91100349656615 85608281368064 [41, 43] := branch (takeCase row_1_6_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 2824110839355065 2653859503344280 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 87547436020007015 82269647384606976 [41, 43] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [31, 41, 43] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 73847213717485 71013938257920 [43] := branch (takeCase (fun _ => quick 280882346191595 (by decide)) (takeCase (fun _ => quick 1999546582229057 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_2 : certified 3027735762416885 2913262276628480 [43] := branch (takeCase (fun _ => quick 12242560598615283 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1801151554085 1690808053760 [41, 43] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2_1 : certified 2289263625242035 2203651271566080 [43] := branch (takeCase (fun _ => quick 6242538228654005 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 55835698176635 52467887418240 [41, 43] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 1730906643475685 1626557347717120 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 53658105947746235 50423330616982400 [41, 43] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [31, 41, 43] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1403097060632215 1349264826975744 [43] := branch (takeCase (fun _ => quick 15879918114643145 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 34221879527615 32125353023232 [41, 43] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 1060878265356065 996889861002168 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 32887226226038015 30904589608349184 [41, 43] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [31, 41, 43] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 650215711024685 610381707443200 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 20156687041765235 18940907359096800 [41, 43] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [31, 41, 43] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 12354098509469015 11597252441422592 [41, 43] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [31, 41, 43] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_1_12 : certified 143865469739300465 130831504104799736 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 31, 41, 43] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (takeCase row_1_12 (capEnd (by decide))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_45 : safe 877453915 865751040 1 45 48 :=
  scan_sound 877453915 865751040 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(4175870513,0),(3,0),(3373813381,0),(5,0),(3,0),(3531575863,0),(7,0),(3,0),(5,0),(1412416895,0),(3,0),(15979957555,1),(65,0),(3,0),(2325789469,0),(14241598523,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(416168801,0),(3,0),(22027410997,1),(7,0),(3,0),(18689158759,0),(4491000893,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_141 : safe 877453915 865751040 1 141 5 :=
  scan_sound 877453915 865751040 1 141 [(3,0),(11,0),(5,0),(3,0),(7896632803,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 877453915 865751040 1 := block (n:=53) (join z_2_1_1_1_11_45 z_2_1_1_1_11_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_45 : safe 877453915 865751040 2 45 48 :=
  scan_sound 877453915 865751040 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(185339585807,0),(7,0),(3,0),(5,0),(1124878639583,0),(3,0),(1719378633143,0),(173786521487,0),(3,0),(65,0),(825521813063,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(890964714527,0),(3,0),(2126661540071,0),(7,0),(3,0),(3072396168047,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_141 : safe 877453915 865751040 2 141 5 :=
  scan_sound 877453915 865751040 2 141 [(3,0),(11,0),(5,0),(3,0),(155,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 877453915 865751040 2 := block (n:=53) (join z_2_1_1_1_12_45 z_2_1_1_1_12_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_45 : safe 877453915 865751040 3 45 48 :=
  scan_sound 877453915 865751040 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(49282643768273,0),(3,0),(65,0),(5,0),(3,0),(60731628843943,0),(7,0),(3,0),(5,0),(105970964650559,0),(3,0),(144992990880235,0),(65,0),(3,0),(36365216561029,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(136401152269409,0),(3,0),(22257949274317,0),(7,0),(3,0),(255523134795319,0),(121826666447333,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_141 : safe 877453915 865751040 3 141 5 :=
  scan_sound 877453915 865751040 3 141 [(3,0),(11,0),(5,0),(3,0),(245339643124603,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 877453915 865751040 3 := block (n:=53) (join z_2_1_1_1_13_45 z_2_1_1_1_13_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_45 : safe 877453915 865751040 4 45 48 :=
  scan_sound 877453915 865751040 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(3963377498788319,0),(3,0),(1487851267754543,0),(5,0),(3,0),(503060224029695,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(19276614322252031,0),(3,0),(22487323371008975,0),(155,0),(3,0),(20145768527783135,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(19304226790101791,0),(3,0),(27308546344872047,0),(7,0),(3,0),(10797496213960895,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_141 : safe 877453915 865751040 4 141 5 :=
  scan_sound 877453915 865751040 4 141 [(3,0),(11,0),(5,0),(3,0),(14261536263100367,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 877453915 865751040 4 := block (n:=53) (join z_2_1_1_1_14_45 z_2_1_1_1_14_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_45 : safe 877453915 865751040 5 45 21 :=
  scan_sound 877453915 865751040 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 877453915 865751040 5 := block (n:=21) z_2_1_1_1_15_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_16_45 : safe 877453915 865751040 6 45 1 :=
  scan_sound 877453915 865751040 6 45 [(3,0)] (by decide)
private lemma b_2_1_1_1_16 : barrier 877453915 865751040 6 := block (n:=1) z_2_1_1_1_16_45 (by decide)
private lemma row_2_1_1_1_1 : certified 877453915 865751040 [] := by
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
private lemma z_2_1_1_1_21_45 : safe 37730518345 37246970880 1 45 48 :=
  scan_sound 37730518345 37246970880 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(356091012371,0),(3,0),(95164281871,0),(5,0),(3,0),(219824569381,0),(7,0),(3,0),(5,0),(267433691645,0),(3,0),(195476951833,0),(65,0),(3,0),(730479637975,0),(745370371121,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(739560939683,0),(3,0),(526365420319,0),(7,0),(3,0),(536916756661,0),(7305001271,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_141 : safe 37730518345 37246970880 1 141 8 :=
  scan_sound 37730518345 37246970880 1 141 [(3,0),(11,0),(5,0),(3,0),(864744961321,0),(95,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 37730518345 37246970880 1 := block (n:=56) (join z_2_1_1_1_21_45 z_2_1_1_1_21_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_45 : safe 37730518345 37246970880 2 45 48 :=
  scan_sound 37730518345 37246970880 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(50966537631917,0),(7,0),(3,0),(5,0),(63015339234077,0),(3,0),(56564005291685,0),(17089853477933,0),(3,0),(65,0),(64525426131029,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(103742156614109,0),(3,0),(46500463819829,0),(7,0),(3,0),(67936032094157,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_141 : safe 37730518345 37246970880 2 141 8 :=
  scan_sound 37730518345 37246970880 2 141 [(3,0),(11,0),(5,0),(3,0),(155,0),(127538174937869,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 37730518345 37246970880 2 := block (n:=56) (join z_2_1_1_1_22_45 z_2_1_1_1_22_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_45 : safe 37730518345 37246970880 3 45 48 :=
  scan_sound 37730518345 37246970880 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(3168883199844851,0),(3,0),(65,0),(5,0),(3,0),(2990506033168501,0),(7,0),(3,0),(5,0),(3152260920021053,0),(3,0),(2769985245599041,0),(65,0),(3,0),(1963099482373903,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5789378994062243,0),(3,0),(3851301599452903,0),(7,0),(3,0),(1144033297729573,0),(3045603822472751,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_141 : safe 37730518345 37246970880 3 141 8 :=
  scan_sound 37730518345 37246970880 3 141 [(3,0),(11,0),(5,0),(3,0),(3780090474420721,0),(1235,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 37730518345 37246970880 3 := block (n:=56) (join z_2_1_1_1_23_45 z_2_1_1_1_23_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_45 : safe 37730518345 37246970880 4 45 27 :=
  scan_sound 37730518345 37246970880 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(119531574599775005,0),(3,0),(194632866013723661,0),(5,0),(3,0),(311581360555093373,0),(7,0),(3,0),(5,0),(155,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 37730518345 37246970880 4 := block (n:=27) z_2_1_1_1_24_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_25_45 : safe 37730518345 37246970880 5 45 1 :=
  scan_sound 37730518345 37246970880 5 45 [(3,0)] (by decide)
private lemma b_2_1_1_1_25 : barrier 37730518345 37246970880 5 := block (n:=1) z_2_1_1_1_25_45 (by decide)
private lemma b_2_1_1_1_26 : barrier 37730518345 37246970880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 37730518345 37246970880 [] := by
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

private lemma row_2_1_1_1 : certified 20405905 19676160 [43] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 19777447703 (by decide)) (takeCase (fun _ => quick 8292752257733 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 6836243851582445 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_45 : safe 35975610515 35516405760 1 45 48 :=
  scan_sound 35975610515 35516405760 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(348147845833,0),(3,0),(458372880125,0),(5,0),(3,0),(54429358943,0),(7,0),(3,0),(5,0),(523443596647,0),(3,0),(656453479931,0),(65,0),(3,0),(388222087637,0),(57475864003,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(657750878329,0),(3,0),(421206589229,0),(7,0),(3,0),(760827173903,0),(290875190773,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_141 : safe 35975610515 35516405760 1 141 8 :=
  scan_sound 35975610515 35516405760 1 141 [(3,0),(11,0),(5,0),(3,0),(159798480683,0),(95,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 35975610515 35516405760 1 := block (n:=56) (join z_2_1_1_2_11_45 z_2_1_1_2_11_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_45 : safe 35975610515 35516405760 2 45 48 :=
  scan_sound 35975610515 35516405760 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(55492800731767,0),(7,0),(3,0),(5,0),(10299075930823,0),(3,0),(19665568587487,0),(38608266707191,0),(3,0),(65,0),(72522290819311,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11763570426631,0),(3,0),(72693748298383,0),(7,0),(3,0),(121399539546583,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_141 : safe 35975610515 35516405760 2 141 8 :=
  scan_sound 35975610515 35516405760 2 141 [(3,0),(11,0),(5,0),(3,0),(155,0),(138811266343831,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 35975610515 35516405760 2 := block (n:=56) (join z_2_1_1_2_12_45 z_2_1_1_2_12_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_45 : safe 35975610515 35516405760 3 45 48 :=
  scan_sound 35975610515 35516405760 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(3350764256881513,0),(3,0),(65,0),(5,0),(3,0),(4785521797099343,0),(7,0),(3,0),(5,0),(6149912068264999,0),(3,0),(2449161162433523,0),(65,0),(3,0),(7686488346294269,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2823409791476089,0),(3,0),(14214542153183237,0),(7,0),(3,0),(17717975268566879,0),(760493265714013,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_141 : safe 35975610515 35516405760 3 141 8 :=
  scan_sound 35975610515 35516405760 3 141 [(3,0),(11,0),(5,0),(3,0),(16350205413466883,0),(1235,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 35975610515 35516405760 3 := block (n:=56) (join z_2_1_1_2_13_45 z_2_1_1_2_13_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_45 : safe 35975610515 35516405760 4 45 27 :=
  scan_sound 35975610515 35516405760 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(108621954866674375,0),(3,0),(199181231355652759,0),(5,0),(3,0),(141430491840321511,0),(7,0),(3,0),(5,0),(155,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 35975610515 35516405760 4 := block (n:=27) z_2_1_1_2_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_15_45 : safe 35975610515 35516405760 5 45 1 :=
  scan_sound 35975610515 35516405760 5 45 [(3,0)] (by decide)
private lemma b_2_1_1_2_15 : barrier 35975610515 35516405760 5 := block (n:=1) z_2_1_1_2_15_45 (by decide)
private lemma b_2_1_1_2_16 : barrier 35975610515 35516405760 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 35975610515 35516405760 [] := by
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

private lemma row_2_1_1_2 : certified 836642105 807191040 [43] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 91537744789 (by decide)) (takeCase (fun _ => quick 7846655345983 (by decide)) (takeCase (fun _ => quick 368631520864573 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_3 : certified 34302326305 33095301120 [43] := branch (takeCase (fun _ => quick 159214680239 (by decide)) (takeCase (fun _ => quick 7444449948557 (by decide)) (takeCase (fun _ => quick 302848589076263 (by decide)) (takeCase (fun _ => quick 3931810748041973 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_4 : certified 1406395378505 1356907814400 [43] := branch (takeCase (fun _ => quick 10072722930967 (by decide)) (takeCase (fun _ => quick 308908687949509 (by decide)) (takeCase (fun _ => quick 7844386832590543 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_5 : certified 57662210518705 55633220858880 [43] := branch (takeCase (fun _ => quick 157449340050239 (by decide)) (takeCase (fun _ => quick 19728614137450301 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6 : certified 2364150631266905 2280962055682560 [43] := branch (takeCase (fun _ => quick 215 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 497705 468480 [41, 43] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_45 : safe 27201071365 26865336960 1 45 48 :=
  scan_sound 27201071365 26865336960 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(56190649051,0),(5,0),(3,0),(272275677673,0),(7,0),(3,0),(5,0),(209383465121,0),(3,0),(218540220013,0),(65,0),(3,0),(522041214787,0),(222316837733,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(534768292991,0),(3,0),(647885296939,0),(7,0),(3,0),(259711340473,0),(351761975843,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_141 : safe 27201071365 26865336960 1 141 11 :=
  scan_sound 27201071365 26865336960 1 141 [(3,0),(11,0),(5,0),(3,0),(653783310013,0),(95,0),(3,0),(5,0),(789875138741,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 27201071365 26865336960 1 := block (n:=59) (join z_2_1_2_1_11_45 z_2_1_2_1_11_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_45 : safe 27201071365 26865336960 2 45 48 :=
  scan_sound 27201071365 26865336960 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(9980000222609,0),(7,0),(3,0),(5,0),(33237848566337,0),(3,0),(40164140161769,0),(43352164012049,0),(3,0),(65,0),(12126193644377,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(67333864417409,0),(3,0),(87539801424569,0),(7,0),(3,0),(67121900588849,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_141 : safe 27201071365 26865336960 2 141 11 :=
  scan_sound 27201071365 26865336960 2 141 [(3,0),(11,0),(5,0),(3,0),(155,0),(114434482289,0),(3,0),(5,0),(51739867110905,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 27201071365 26865336960 2 := block (n:=59) (join z_2_1_2_1_12_45 z_2_1_2_1_12_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_45 : safe 27201071365 26865336960 3 45 48 :=
  scan_sound 27201071365 26865336960 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(1391921265914233,0),(7,0),(3,0),(5,0),(1217243159255009,0),(3,0),(5165803609465525,0),(65,0),(3,0),(6134388902199259,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1005163778904959,0),(3,0),(7544445960702355,0),(7,0),(3,0),(8192989615118569,0),(4614596357054843,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_141 : safe 27201071365 26865336960 3 141 11 :=
  scan_sound 27201071365 26865336960 3 141 [(3,0),(11,0),(5,0),(3,0),(13364271438072613,0),(1235,0),(3,0),(5,0),(436111807664909,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 27201071365 26865336960 3 := block (n:=59) (join z_2_1_2_1_13_45 z_2_1_2_1_13_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_45 : safe 27201071365 26865336960 4 45 30 :=
  scan_sound 27201071365 26865336960 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(130824289507991921,0),(5,0),(3,0),(131099407789569185,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(347290406297514401,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 27201071365 26865336960 4 := block (n:=30) z_2_1_2_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_15_45 : safe 27201071365 26865336960 5 45 2 :=
  scan_sound 27201071365 26865336960 5 45 [(3,0),(0,0)] (by decide)
private lemma b_2_1_2_1_15 : barrier 27201071365 26865336960 5 := block (n:=2) z_2_1_2_1_15_45 (by decide)
private lemma b_2_1_2_1_16 : barrier 27201071365 26865336960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 27201071365 26865336960 [] := by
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

private lemma row_2_1_2_1 : certified 632583055 610575840 [43] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 172588522787 (by decide)) (takeCase (fun _ => quick 9048286171913 (by decide)) (takeCase (fun _ => quick 200602949487131 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_2_2 : certified 25935905255 25048146960 [43] := branch (takeCase (fun _ => quick 138564015385 (by decide)) (takeCase (fun _ => quick 5806936321099 (by decide)) (takeCase (fun _ => quick 296775006842593 (by decide)) (takeCase (fun _ => quick 7340662946548867 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_3 : certified 1063372115455 1026988562880 [43] := branch (takeCase (fun _ => quick 6549785133425 (by decide)) (takeCase (fun _ => quick 377424928367699 (by decide)) (takeCase (fun _ => quick 9924184714337273 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 43598256733655 42106545615600 [43] := branch (takeCase (fun _ => quick 213273005247817 (by decide)) (takeCase (fun _ => quick 13079923550767099 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 1787528526079855 1726368384777120 [43] := branch (takeCase (fun _ => quick 5091794882999393 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 15428855 14537520 [41, 43] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 19610074705 18928465920 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 804013062905 776517780480 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 32964535579105 31837679677440 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 1351545958743305 1305345317452800 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 478294505 450677760 [41, 43] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 607912315855 586783058400 [43] := branch (takeCase (fun _ => quick 4588710070337 (by decide)) (takeCase (fun _ => quick 89567932193699 (by decide)) (takeCase (fun _ => quick 2604340294889033 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 24924404950055 24072076419600 [43] := branch (takeCase (fun _ => quick 109182146013337 (by decide)) (takeCase (fun _ => quick 4232954633340619 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 1021900602952255 986969104228800 [43] := branch (takeCase (fun _ => quick 3152391491640497 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 14827129655 13971025200 [41, 43] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 18845281791505 18190275425280 [43] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 772656553451705 746234394232320 [43] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 459641019305 433101795840 [41, 43] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 584203735536655 563898538798560 [43] := branch (takeCase (fun _ => quick 384143254143233 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 14248871598455 13426155685680 [41, 43] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 441715019552105 416210826270720 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 13693165606115255 12902535614406960 [41, 43] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [31, 41, 43] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_45 : safe 16671624385 16492557312 1 45 48 :=
  scan_sound 16671624385 16492557312 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(659621706341,0),(3,0),(1264787446369,0),(13,0),(3,0),(1165195480591,0),(99791476793,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(963810701719,0),(7,0),(3,0),(134291073757,0),(204498934895,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_141 : safe 16671624385 16492557312 1 141 23 :=
  scan_sound 16671624385 16492557312 1 141 [(3,0),(11,0),(5,0),(3,0),(187896278257,0),(19,0),(3,0),(5,0),(573302936009,0),(3,0),(7,0),(41,0),(3,0),(264229140787,0),(13,0),(3,0),(2812460167417,0),(5,0),(3,0),(407939815207,0),(13,0),(3,0),(5,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 16671624385 16492557312 1 := block (n:=71) (join z_2_2_1_1_11_45 z_2_2_1_1_11_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_45 : safe 16671624385 16492557312 2 45 48 :=
  scan_sound 16671624385 16492557312 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(79831967798405,0),(3,0),(51966364277837,0),(96955118819861,0),(3,0),(13,0),(79459787029373,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(87970600603229,0),(7,0),(3,0),(227773549697717,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_141 : safe 16671624385 16492557312 2 141 23 :=
  scan_sound 16671624385 16492557312 2 141 [(3,0),(11,0),(5,0),(3,0),(31,0),(296711264091125,0),(3,0),(5,0),(345910459966493,0),(3,0),(7,0),(19,0),(3,0),(353034449740949,0),(13,0),(3,0),(253686851020541,0),(5,0),(3,0),(175874211171773,0),(212116396012973,0),(3,0),(5,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 16671624385 16492557312 2 := block (n:=71) (join z_2_2_1_1_12_45 z_2_2_1_1_12_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_45 : safe 16671624385 16492557312 3 45 48 :=
  scan_sound 16671624385 16492557312 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(903963099568805,0),(3,0),(13011469141168585,0),(65,0),(3,0),(2127875815697671,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(4486260111607711,0),(7,0),(3,0),(6196903214142925,0),(890180779967783,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_141 : safe 16671624385 16492557312 3 141 23 :=
  scan_sound 16671624385 16492557312 3 141 [(3,0),(11,0),(5,0),(3,0),(6368115962000377,0),(247,0),(3,0),(5,0),(2897701427731841,0),(3,0),(7,0),(205,0),(3,0),(7125481858963555,0),(13,0),(3,0),(205,0),(5,0),(3,0),(10844093488114639,0),(13,0),(3,0),(5,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 16671624385 16492557312 3 := block (n:=71) (join z_2_2_1_1_13_45 z_2_2_1_1_13_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_45 : safe 16671624385 16492557312 4 45 35 :=
  scan_sound 16671624385 16492557312 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(31,0),(3,0),(155,0),(1418698763041131749,0),(3,0),(920621202032755925,0),(31,0),(3,0),(1661738065462508933,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 16671624385 16492557312 4 := block (n:=35) z_2_2_1_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_15_45 : safe 16671624385 16492557312 5 45 4 :=
  scan_sound 16671624385 16492557312 5 45 [(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_2_2_1_1_15 : barrier 16671624385 16492557312 5 := block (n:=4) z_2_2_1_1_15_45 (by decide)
private lemma b_2_2_1_1_16 : barrier 16671624385 16492557312 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 16671624385 16492557312 [] := by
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

private lemma row_2_2_1_1 : certified 387712195 374830848 [43] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 430420404047 (by decide)) (takeCase (fun _ => quick 1211543135597 (by decide)) (takeCase (fun _ => quick 25809808242887 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_2 : certified 15896199995 15376989312 [43] := branch (takeCase (fun _ => quick 577690547389 (by decide)) (takeCase (fun _ => quick 22635489172663 (by decide)) (takeCase (fun _ => quick 4597375244197 (by decide)) (takeCase (fun _ => quick 29492063842471279 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 651744199795 630465486336 [43] := branch (takeCase (fun _ => quick 19027029973109 (by decide)) (takeCase (fun _ => quick 144320577846239 (by decide)) (takeCase (fun _ => quick 6305621251815197 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 26721512191595 25849093864320 [43] := branch (takeCase (fun _ => quick 63407823107437 (by decide)) (takeCase (fun _ => quick 4500539444708167 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 1095581999855395 1059812857361664 [43] := branch (takeCase (fun _ => quick 35901669679818149 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 9456395 8924544 [41, 43] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 12019078045 11631469752 [43] := branch (takeCase (fun _ => quick 180351321275 (by decide)) (takeCase (fun _ => quick 3789831872105 (by decide)) (takeCase (fun _ => quick 169930045445747 (by decide)) (takeCase (fun _ => quick 23957753601913193 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 492782199845 477167199588 [43] := branch (takeCase (fun _ => quick 15988010603395 (by decide)) (takeCase (fun _ => quick 404465850781405 (by decide)) (takeCase (fun _ => quick 6069063419260507 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 20204070193645 19564132122864 [43] := branch (takeCase (fun _ => quick 131150637226475 (by decide)) (takeCase (fun _ => quick 3473181077635121 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 828366877939445 802129693977180 [43] := branch (takeCase (fun _ => quick 5624869556484835 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 293148245 276939756 [41, 43] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 372591419395 360587275776 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 15276248195195 14792663718144 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 626326176002995 606507797855232 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 9087595595 8585411328 [41, 43] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 11550334001245 11178217262520 [43] := branch (takeCase (fun _ => quick 86638213242395 (by decide)) (takeCase (fun _ => quick 1965533693965313 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 473563694051045 458573055793380 [43] := branch (takeCase (fun _ => quick 3841619136686899 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 281715463445 266148030060 [41, 43] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 358060354038595 346524746851584 [43] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 8733179366795 8250589210752 [41, 43] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 270728560370645 255768265812204 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 8392585371489995 7928816240457216 [41, 43] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [31, 41, 43] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (capEnd (by decide)))))))))

private lemma row_2_3_1_1 : certified 7366531705 7122769920 [43] := branch (takeCase (fun _ => quick 41809897799 (by decide)) (takeCase (fun _ => quick 253780961621 (by decide)) (takeCase (fun _ => quick 20679393719423 (by decide)) (takeCase (fun _ => quick 4959310531559165 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 302027799905 292203156480 [43] := branch (takeCase (fun _ => quick 292945775599 (by decide)) (takeCase (fun _ => quick 22165325544781 (by decide)) (takeCase (fun _ => quick 1140091473945703 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 12383139796105 11980499005440 [43] := branch (takeCase (fun _ => quick 27117098929751 (by decide)) (takeCase (fun _ => quick 3350601045133445 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 507708731640305 491200628812800 [43] := branch (takeCase (fun _ => quick 4178245507361407 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 179671505 169589760 [41, 43] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 228362482855 221028454080 [43] := branch (takeCase (fun _ => quick 1517556655577 (by decide)) (takeCase (fun _ => quick 54860629020299 (by decide)) (takeCase (fun _ => quick 2576072271536033 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 9362861797055 9067429199520 [43] := branch (takeCase (fun _ => quick 68633361163057 (by decide)) (takeCase (fun _ => quick 1080788895778291 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 383877333679255 371769859762560 [43] := branch (takeCase (fun _ => quick 1296411125481161 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 5569816655 5262582240 [41, 43] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 7079236968505 6852104663040 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 290248715708705 281099436533760 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 172664316305 163145349120 [41, 43] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 219456346023655 212415467140800 [43] := branch (takeCase (fun _ => quick 104545268445977 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 5352593805455 5057511122400 [41, 43] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 165930407969105 156782850094080 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 5143842647042255 4860268358216160 [41, 43] := branch (capEnd (by decide))

private lemma row_2_3_7 : certified 159459122058309905 150668319110000640 [41, 43] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [31, 41, 43] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 139964102395 135333612288 [43] := branch (takeCase (fun _ => quick 2787756770429 (by decide)) (takeCase (fun _ => quick 53971671349751 (by decide)) (takeCase (fun _ => quick 394855656374117 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 5738528198195 5551900332672 [43] := branch (takeCase (fun _ => quick 60257971791925 (by decide)) (takeCase (fun _ => quick 6470398147433887 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 235279656125995 227631135868416 [43] := branch (takeCase (fun _ => quick 7901938544214317 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 3413758595 3222228864 [41, 43] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 4338887174245 4199571156312 [43] := branch (takeCase (fun _ => quick 123505450843619 (by decide)) (takeCase (fun _ => quick 7048678311178145 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 177894374144045 172282407198228 [43] := branch (takeCase (fun _ => quick 757696238326651 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 105826516445 99989789436 [41, 43] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 134505502401595 130190935021056 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 3280622009795 3099784167168 [41, 43] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 101699282303645 96093409876860 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_5 : certified 3152677751412995 2978895806877312 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 97733010293802845 92345770113891324 [41, 43] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [31, 41, 43] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2659317945505 2571339617280 [43] := branch (takeCase (fun _ => quick 10302655835951 (by decide)) (takeCase (fun _ => quick 747411090833165 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 109032035765705 105486146680320 [43] := branch (takeCase (fun _ => quick 56360841465751 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 64861413305 61222371840 [41, 43] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 82438856310655 79791882498720 [43] := branch (takeCase (fun _ => quick 617213307209969 (by decide)) (takeCase (fun _ => quick 15397115368490675 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_2 : certified 3379993108736855 3273366989173680 [43] := branch (takeCase (fun _ => quick 10954938104421961 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 2010703812455 1899806726160 [41, 43] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 2555604545630305 2473628711823360 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 62331818186105 58895921710080 [41, 43] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 1932286363769255 1825775486211600 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 59900877276846905 56599041985758720 [41, 43] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [31, 41, 43] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 50527040964595 48855453712128 [43] := branch (takeCase (fun _ => quick 1887105829270517 (by decide)) (takeCase (fun _ => quick 51192137698647647 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2 : certified 2071608679548395 2004236827285632 [43] := branch (takeCase (fun _ => quick 21797087785107181 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 1232366852795 1163225088384 [41, 43] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 1566338269902445 1516045798004472 [43] := branch (takeCase (fun _ => quick 38104300990747883 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 38203372436645 36096328523916 [41, 43] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 1184304545535995 1119022535025408 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 36713440911615845 34689734936571660 [41, 43] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [31, 41, 43] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 960013778327305 928253621514240 [43] := branch (takeCase (fun _ => quick 2167631941017815 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 23414970203105 22101276702720 [41, 43] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 725864076296255 685830242681280 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 22501786365183905 21261428188016640 [41, 43] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [31, 41, 43] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 444884433858995 419924257375104 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 13791417449628845 13030774611671196 [41, 43] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [31, 41, 43] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 8452804243320905 7978560890150400 [41, 43] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [31, 41, 43] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10_1 : certified 160603280623097195 151592656912881024 [41, 43] := branch (capEnd (by decide))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [31, 41, 43] := branch (takeCase row_2_10_1 (capEnd (by decide)))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 31, 41, 43] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_45 : safe 11406900895 11259494400 1 45 48 :=
  scan_sound 11406900895 11259494400 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(174161409461,0),(3,0),(28700701273,0),(5,0),(3,0),(102976153171,0),(7,0),(3,0),(5,0),(32683740347,0),(3,0),(135422603839,0),(65,0),(3,0),(197784998737,0),(163827589991,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(245932965797,0),(3,0),(42525549769,0),(7,0),(3,0),(196783814467,0),(168646881521,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_141 : safe 11406900895 11259494400 1 141 7 :=
  scan_sound 11406900895 11259494400 1 141 [(3,0),(11,0),(5,0),(3,0),(62869453231,0),(95,0),(3,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 11406900895 11259494400 1 := block (n:=55) (join z_3_1_1_1_11_45 z_3_1_1_1_11_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_45 : safe 11406900895 11259494400 2 45 48 :=
  scan_sound 11406900895 11259494400 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(588573714059,0),(7,0),(3,0),(5,0),(5251904426651,0),(3,0),(3122784809939,0),(7796551269131,0),(3,0),(65,0),(987731416739,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(415221984731,0),(3,0),(22443900595139,0),(7,0),(3,0),(12185047617131,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_141 : safe 11406900895 11259494400 2 141 7 :=
  scan_sound 11406900895 11259494400 2 141 [(3,0),(11,0),(5,0),(3,0),(155,0),(33845177257259,0),(3,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 11406900895 11259494400 2 := block (n:=55) (join z_3_1_1_1_12_45 z_3_1_1_1_12_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_45 : safe 11406900895 11259494400 3 45 48 :=
  scan_sound 11406900895 11259494400 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(474637903793621,0),(3,0),(65,0),(5,0),(3,0),(1188810245054851,0),(7,0),(3,0),(5,0),(689139100820603,0),(3,0),(1709048705479639,0),(65,0),(3,0),(1355905018675033,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(234395019158693,0),(3,0),(1610949937841089,0),(7,0),(3,0),(2965001945469523,0),(3528855604607801,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_141 : safe 11406900895 11259494400 3 141 7 :=
  scan_sound 11406900895 11259494400 3 141 [(3,0),(11,0),(5,0),(3,0),(646900770693031,0),(1235,0),(3,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 11406900895 11259494400 3 := block (n:=55) (join z_3_1_1_1_13_45 z_3_1_1_1_13_141) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_45 : safe 11406900895 11259494400 4 45 40 :=
  scan_sound 11406900895 11259494400 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(81397294101840539,0),(3,0),(55387010682443819,0),(5,0),(3,0),(75513353018430779,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(201261729213304379,0),(3,0),(136333049616687179,0),(155,0),(3,0),(257017450662330779,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 11406900895 11259494400 4 := block (n:=40) z_3_1_1_1_14_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_15_45 : safe 11406900895 11259494400 5 45 6 :=
  scan_sound 11406900895 11259494400 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_3_1_1_1_15 : barrier 11406900895 11259494400 5 := block (n:=6) z_3_1_1_1_15_45 (by decide)
private lemma b_3_1_1_1_16 : barrier 11406900895 11259494400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 11406900895 11259494400 [] := by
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

private lemma row_3_1_1_1 : certified 265276765 255897600 [43] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 19363885073 (by decide)) (takeCase (fun _ => quick 2964991882931 (by decide)) (takeCase (fun _ => quick 55826953881497 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 10876347365 10497894400 [43] := branch (takeCase (fun _ => quick 88291511139 (by decide)) (takeCase (fun _ => quick 614007293353 (by decide)) (takeCase (fun _ => quick 13346946919291 (by decide)) (takeCase (fun _ => quick 1697664842721777 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 445930241965 430419763200 [43] := branch (takeCase (fun _ => quick 1355691143339 (by decide)) (takeCase (fun _ => quick 69663435624833 (by decide)) (takeCase (fun _ => quick 1328942539797251 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 18283139920565 17647216384000 [43] := branch (takeCase (fun _ => quick 48989712143539 (by decide)) (takeCase (fun _ => quick 3336955672664473 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 749608736743165 723535877836800 [43] := branch (takeCase (fun _ => quick 3041533290772859 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 6470165 6092800 [41, 43] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 8223579715 7940822400 [43] := branch (takeCase (fun _ => quick 55650538949 (by decide)) (takeCase (fun _ => quick 464041007183 (by decide)) (takeCase (fun _ => quick 10544274097901 (by decide)) (takeCase (fun _ => quick 1413239733355847 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 337166768315 325762785600 [43] := branch (takeCase (fun _ => quick 1396020292669 (by decide)) (takeCase (fun _ => quick 51151464939703 (by decide)) (takeCase (fun _ => quick 225778009223461 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 13823837500915 13356463276800 [43] := branch (takeCase (fun _ => quick 91463848337909 (by decide)) (takeCase (fun _ => quick 1802329823613023 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 566777337537515 547615183416000 [43] := branch (takeCase (fun _ => quick 3445007641849069 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 200575115 189067200 [41, 43] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 254930971165 246173491200 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 10452169817765 10098974412800 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 428538962528365 414063812198400 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 6217828565 5861273600 [41, 43] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 7902860106115 7631386224000 [43] := branch (takeCase (fun _ => quick 31743182824709 (by decide)) (takeCase (fun _ => quick 1130183374706063 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 324017264350715 313068534856000 [43] := branch (takeCase (fun _ => quick 1181545553933949 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 192752685515 181699672000 [41, 43] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 244988663289565 236572980940800 [43] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 5975333250965 5632690022400 [41, 43] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 185235330779915 174613390884800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_7 : certified 5742295254177365 5413015117619200 [41, 43] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [31, 41, 43] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (capEnd (by decide)))))))))

private lemma row_3_2_1_1 : certified 5040258535 4874849280 [43] := branch (takeCase (fun _ => quick 21250128665 (by decide)) (takeCase (fun _ => quick 890301561803 (by decide)) (takeCase (fun _ => quick 4936003879649 (by decide)) (takeCase (fun _ => quick 352729961930531 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 206650599935 199984888320 [43] := branch (takeCase (fun _ => quick 1042966030705 (by decide)) (takeCase (fun _ => quick 54158769048787 (by decide)) (takeCase (fun _ => quick 564691349636089 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 8472674597335 8199496488960 [43] := branch (takeCase (fun _ => quick 8145120776201 (by decide)) (takeCase (fun _ => quick 36686715087515 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 347379658490735 336179472115200 [43] := branch (takeCase (fun _ => quick 2864102406593761 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 122933135 116067840 [41, 43] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 156248014585 151272666720 [43] := branch (takeCase (fun _ => quick 1073368552775 (by decide)) (takeCase (fun _ => quick 55832614984469 (by decide)) (takeCase (fun _ => quick 1007551547239679 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 6406168597985 6205781065680 [43] := branch (takeCase (fun _ => quick 20804332611439 (by decide)) (takeCase (fun _ => quick 461299145937853 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 262652912517385 254440625423040 [43] := branch (takeCase (fun _ => quick 1066666776695255 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 3810927185 3601730160 [41, 43] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 4843688452135 4689605007360 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 198591226537535 192385462563840 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 118138742735 111657262080 [41, 43] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 150154342016185 145377907567200 [43] := branch (takeCase (fun _ => quick 1143502799782151 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 3662301024785 3461378751600 [41, 43] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 113531331768335 107302744926720 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_6 : certified 3519471284818385 3326385096355440 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 109103609829369935 103117937990645760 [41, 43] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [31, 41, 43] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 95764912165 92634931200 [43] := branch (takeCase (fun _ => quick 253621478819 (by decide)) (takeCase (fun _ => quick 22097390394473 (by decide)) (takeCase (fun _ => quick 1068907884861371 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 3926361398765 3800237772800 [43] := branch (takeCase (fun _ => quick 7389738615019 (by decide)) (takeCase (fun _ => quick 657754393276993 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 160980817349365 155811954278400 [43] := branch (takeCase (fun _ => quick 730157826362099 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 2335729565 2205593600 [41, 43] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 2968712277115 2874577708800 [43] := branch (takeCase (fun _ => quick 24301094400509 (by decide)) (takeCase (fun _ => quick 123463366378103 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 121717203361715 117926128387200 [43] := branch (takeCase (fun _ => quick 901152166280629 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 72407616515 68442326400 [41, 43] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 92030080590565 89114803814400 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_2 : certified 3773233304213165 3655828737433600 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 2244636111965 2121781043200 [41, 43] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 2852932498307515 2762561813088000 [43] := branch (takeCase (fun _ => quick 15721893545521469 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 69583719470915 65775281264000 [41, 43] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 2157095303598365 2039033788108800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 66869954411549315 63210047500297600 [41, 43] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [31, 41, 43] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1819533331135 1760076487680 [43] := branch (takeCase (fun _ => quick 7435648689713 (by decide)) (takeCase (fun _ => quick 68332907348243 (by decide)) (takeCase (fun _ => quick 6494666842074809 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_2 : certified 74600866576535 72205042577920 [43] := branch (takeCase (fun _ => quick 482318026116809 (by decide)) (takeCase (fun _ => quick 307761128962267 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_3 : certified 3058635529637935 2960448652277760 [43] := branch (takeCase (fun _ => quick 23203317455504801 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 44378861735 41906583040 [41, 43] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 56405533265185 54617373508320 [43] := branch (takeCase (fun _ => quick 74123328455087 (by decide)) (takeCase (fun _ => quick 18176099393246573 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 2312626863872585 2240612727496080 [43] := branch (takeCase (fun _ => quick 11449634747328727 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 1375744713785 1300413654960 [41, 43] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 1748571531220735 1693193581148160 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 42648086127335 40314132884480 [41, 43] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 1322090669947385 1249739428999600 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 40984810768368935 38741923608568320 [41, 43] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [31, 41, 43] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 34571133291565 33441466060800 [43] := branch (takeCase (fun _ => quick 92692341227819 (by decide)) (takeCase (fun _ => quick 10170694443864833 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 1417416464954165 1371896333875200 [43] := branch (takeCase (fun _ => quick 10531063626412339 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 843198372965 796225382400 [41, 43] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 1071705132038515 1037730493699200 [43] := branch (takeCase (fun _ => quick 219847195358069 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 26139149561915 24707868897600 [41, 43] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 810313636419365 765968817868800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 25119722729000315 23745058235976000 [41, 43] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [31, 41, 43] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 656851532539735 635387867950080 [43] := branch (takeCase (fun _ => quick 2780933223959945 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 16020769086335 15128282570240 [41, 43] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 496643841676385 469449518507760 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 15395959091967935 14553407832570880 [41, 43] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [31, 41, 43] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 304394612640365 287437369139200 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 9436232991851315 8919540861100800 [41, 43] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [31, 41, 43] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 5783497640166935 5461310013949440 [41, 43] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [31, 41, 43] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 109886455163171765 103764890265344000 [41, 43] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [31, 41, 43] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 31, 41, 43] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 3448597945 3326776320 [43] := branch (takeCase (fun _ => quick 20452048007 (by decide)) (takeCase (fun _ => quick 675517227797 (by decide)) (takeCase (fun _ => quick 45135245066687 (by decide)) (takeCase (fun _ => quick 2022683922100925 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 141392515745 136477038080 [43] := branch (takeCase (fun _ => quick 162636866863 (by decide)) (takeCase (fun _ => quick 40061379871501 (by decide)) (takeCase (fun _ => quick 1339184234909607 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 5797093145545 5595637770240 [43] := branch (takeCase (fun _ => quick 28936910269847 (by decide)) (takeCase (fun _ => quick 2054376117968453 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 237680818967345 229421227788800 [43] := branch (takeCase (fun _ => quick 353168266057663 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 84112145 79208960 [41, 43] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 106906536295 103234027680 [43] := branch (takeCase (fun _ => quick 342671129369 (by decide)) (takeCase (fun _ => quick 36881723308523 (by decide)) (takeCase (fun _ => quick 804682508730977 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 4383167988095 4235053087920 [43] := branch (takeCase (fun _ => quick 24434416042609 (by decide)) (takeCase (fun _ => quick 912188041810003 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 179709887511895 173639634557760 [43] := branch (takeCase (fun _ => quick 1300078084968329 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 2607476495 2457953040 [41, 43] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 3314102625145 3200358819840 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 135878207630945 131290910632960 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 80831771345 76199019520 [41, 43] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 102737181379495 99211227376800 [43] := branch (takeCase (fun _ => quick 364486190373593 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 2505784911695 2362172080400 [41, 43] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_5_1 : certified 3184852622764345 3075548152642560 [43] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 77679332262545 73227336967680 [41, 43] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 2408059300138895 2270047448473360 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 74649838304305745 70371470905149440 [41, 43] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [31, 41, 43] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 65523360955 63375088896 [43] := branch (takeCase (fun _ => quick 36900551741 (by decide)) (takeCase (fun _ => quick 15249199308599 (by decide)) (takeCase (fun _ => quick 265336196091173 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2686457799155 2599887575424 [43] := branch (takeCase (fun _ => quick 55191254432245 (by decide)) (takeCase (fun _ => quick 3517722157058527 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 110144769765355 106596899523072 [43] := branch (takeCase (fun _ => quick 3121238305811693 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1598130755 1508930688 [41, 43] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 2031224189605 1966608227304 [43] := branch (takeCase (fun _ => quick 16358351893379 (by decide)) (takeCase (fun _ => quick 1839936615593369 (by decide)) (takeCase (fun _ => quick 10267779953347643 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_2 : certified 83280191773805 80677761324876 [43] := branch (takeCase (fun _ => quick 1449362121422299 (by decide)) (takeCase (fun _ => quick 152285775304940929 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_3 : certified 3414487862726005 3307835038325328 [43] := branch (takeCase (fun _ => quick 89277158255636147 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 49542053405 46824005412 [41, 43] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 62967949877755 60966835517952 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 2581685944987955 2501091847557888 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 1535803655555 1451591321856 [41, 43] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 1952006446210405 1889973881528040 [43] := branch (takeCase (fun _ => quick 14516554625227427 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 47609913322205 44999378131620 [41, 43] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 1475907312988355 1394980769234304 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 45753126702639005 43244403893417508 [41, 43] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [31, 41, 43] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 1244943858145 1204293027840 [43] := branch (takeCase (fun _ => quick 806636798063 (by decide)) (takeCase (fun _ => quick 113860858985165 (by decide)) (takeCase (fun _ => quick 6987054568488167 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2 : certified 51042698183945 49404687784960 [43] := branch (takeCase (fun _ => quick 168642517909207 (by decide)) (takeCase (fun _ => quick 15182420742033925 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3 : certified 2092750625541745 2025620872826880 [43] := branch (takeCase (fun _ => quick 4398406448871167 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 30364484345 28673643520 [41, 43] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 38593259602495 37370718020160 [43] := branch (takeCase (fun _ => quick 147732560406449 (by decide)) (takeCase (fun _ => quick 9272416613698067 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 1582323643702295 1533089217827040 [43] := branch (takeCase (fun _ => quick 981023295015241 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 941299014695 889779000480 [41, 43] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 1196391047677345 1158529892782080 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 29180269455545 27584045066240 [41, 43] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 904588353121895 855106293104800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 28042238946778745 26508295982300160 [41, 43] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [31, 41, 43] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 23653933304755 22881733867776 [43] := branch (takeCase (fun _ => quick 926328061366709 (by decide)) (takeCase (fun _ => quick 28539632779144607 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 969811265494955 938695891766144 [43] := branch (takeCase (fun _ => quick 31327994390296237 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 576925202555 544803187328 [41, 43] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 733271932447405 710048804084424 [43] := branch (takeCase (fun _ => quick 8588664932529995 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 17884681279205 16905923906772 [41, 43] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 554425119655355 524100666209536 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 17187178709316005 16247137677595220 [41, 43] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [31, 41, 43] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 449424732790345 434753109826560 [43] := branch (takeCase (fun _ => quick 3340843567570967 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 10961578848545 10351264519680 [41, 43] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 339808944304895 321212677126320 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 10534077273451745 9957916467932160 [41, 43] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [31, 41, 43] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 208269998122355 196674029834368 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 6456369941793005 6103040988297732 [41, 43] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [31, 41, 43] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 3957129964324745 3736806570813440 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_7_2 : certified 122671028894067095 115957778900554560 [41, 43] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [31, 41, 43] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 75185469322170155 70999324849415808 [41, 43] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [31, 41, 43] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 31, 41, 43] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 44831773285 43248199680 [43] := branch (takeCase (fun _ => quick 293349021155 (by decide)) (takeCase (fun _ => quick 6339364275497 (by decide)) (takeCase (fun _ => quick 584135913531899 (by decide)) (takeCase (fun _ => quick 19828455101914481 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_1_2 : certified 1838102704685 1774205905920 [43] := branch (takeCase (fun _ => quick 15050174641963 (by decide)) (takeCase (fun _ => quick 198351383162113 (by decide)) (takeCase (fun _ => quick 22408674345905539 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_3 : certified 75362210892085 72743471861760 [43] := branch (takeCase (fun _ => quick 609557661824819 (by decide)) (takeCase (fun _ => quick 25699388161370393 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_4 : certified 3089850646575485 2982483376051200 [43] := branch (takeCase (fun _ => quick 6222704519387131 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 1093457885 1029719040 [41, 43] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 1389784971835 1342045696320 [43] := branch (takeCase (fun _ => quick 1048396236221 (by decide)) (takeCase (fun _ => quick 83674401663095 (by decide)) (takeCase (fun _ => quick 4999930077822629 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_2 : certified 56981183845235 55055827018080 [43] := branch (takeCase (fun _ => quick 273445637319157 (by decide)) (takeCase (fun _ => quick 20371125504434623 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 2336228537654635 2257320861210240 [43] := branch (takeCase (fun _ => quick 1752307054766189 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 33897194435 31953468960 [41, 43] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 43083334126885 41604768092160 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 1766416699202285 1706786081495040 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 1050813027485 990589716480 [41, 43] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 1335583357933435 1289749162363200 [43] := branch (takeCase (fun _ => quick 3839357879876861 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 32575203852035 30708313389600 [41, 43] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 1009831319413085 951957747256320 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 31304770901805635 29510690197124640 [41, 43] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [31, 41, 43] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 851803692415 823878203904 [43] := branch (takeCase (fun _ => quick 16876319122673 (by decide)) (takeCase (fun _ => quick 85865046203219 (by decide)) (takeCase (fun _ => quick 4201495666420601 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 34923951389015 33798622507776 [43] := branch (takeCase (fun _ => quick 1166221284424585 (by decide)) (takeCase (fun _ => quick 30635311171156507 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 1431882006949615 1385763138966528 [43] := branch (takeCase (fun _ => quick 23254095362744417 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 20775699815 19616147712 [41, 43] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 26405914464865 25565970514896 [43] := branch (takeCase (fun _ => quick 139444282808111 (by decide)) (takeCase (fun _ => quick 11817694055448989 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 1082642493059465 1048813504694424 [43] := branch (takeCase (fun _ => quick 28089386444741719 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 644046694265 608713583688 [41, 43] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 818583348410815 792570832155648 [43] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 19965447522215 18870734098944 [41, 43] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 618928873188665 584993370071880 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 19186795068848615 18134795085232896 [41, 43] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [31, 41, 43] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 16184270155885 15655848284160 [43] := branch (takeCase (fun _ => quick 44349936535403 (by decide)) (takeCase (fun _ => quick 2318606665221569 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 663555076391285 642262537943040 [43] := branch (takeCase (fun _ => quick 1046848731155827 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 394738296485 372758292480 [41, 43] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 501712374832435 485820542067840 [43] := branch (takeCase (fun _ => quick 4134157942556981 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 12236887191035 11567155763520 [41, 43] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 379343502922085 358593477365760 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 11759648590584635 11116409447035200 [41, 43] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [31, 41, 43] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 307501132961815 297463279809024 [43] := branch (takeCase (fun _ => quick 1030897945779785 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 7500027633215 7082459043072 [41, 43] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 232500856629665 219777557180328 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 7207526555519615 6813325599435264 [41, 43] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [31, 41, 43] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 142500525031085 134566773304320 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 4417516275963635 4175775184099680 [41, 43] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 136943004554872685 129453235918755840 [41, 43] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [31, 41, 43] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2707509975590615 2556768744268032 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 83932809243309065 79339730095567368 [41, 43] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [31, 41, 43] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 51442689536221685 48578606192578560 [41, 43] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [31, 41, 43] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 31, 41, 43] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 582813052705 562226703360 [43] := branch (takeCase (fun _ => quick 2168063422895 (by decide)) (takeCase (fun _ => quick 22196922176141 (by decide)) (takeCase (fun _ => quick 3233997038864423 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 23895335160905 23064681187840 [43] := branch (takeCase (fun _ => quick 5509025289751 (by decide)) (takeCase (fun _ => quick 1486351806059461 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 979708741597105 945665315051520 [43] := branch (takeCase (fun _ => quick 1347957503968319 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 14214952505 13386350080 [41, 43] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 18067204633855 17446597388640 [43] := branch (takeCase (fun _ => quick 90338608614641 (by decide)) (takeCase (fun _ => quick 4940461722435059 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 740755389988055 715725888110160 [43] := branch (takeCase (fun _ => quick 1762449557089609 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 440663527655 415395175920 [41, 43] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 560083343649505 540862088632320 [43] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 13660569357305 12877668776960 [41, 43] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 423477650076455 399208150409200 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 13127807152370105 12375453081008640 [41, 43] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [31, 41, 43] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 11073448001395 10710418699008 [43] := branch (takeCase (fun _ => quick 374894429060981 (by decide)) (takeCase (fun _ => quick 17438804049959135 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 454011368057195 439382176628352 [43] := branch (takeCase (fun _ => quick 416910926787181 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 270084097595 255009969024 [41, 43] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 343276888043245 332357680253592 [43] := branch (takeCase (fun _ => quick 10133698162274987 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 8372607025445 7913278101276 [41, 43] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 259550817788795 245319590201088 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 8046075351452645 7604915265295260 [41, 43] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [31, 41, 43] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1 : certified 210395512026505 203526066616320 [43] := branch (takeCase (fun _ => quick 1717342266568535 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 5131597854305 4845858728960 [41, 43] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 159079533483455 150373053683040 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 4931465537987105 4661716097259520 [41, 43] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 152875431677600255 144513350448130400 [41, 43] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [31, 41, 43] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 97500359231795 92071985167744 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_4_2 : certified 3022511136185645 2857108789736556 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 93697845221754995 88573249731369728 [41, 43] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [31, 41, 43] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1852506825404105 1749368387504640 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 57427711587527255 54285087774753360 [41, 43] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [31, 41, 43] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 35197629682677995 33238000031905664 [41, 43] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [31, 41, 43] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 31, 41, 43] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 7576569685165 7308947251200 [43] := branch (takeCase (fun _ => quick 53936797269419 (by decide)) (takeCase (fun _ => quick 2754993707546753 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 310639357091765 299840859852800 [43] := branch (takeCase (fun _ => quick 1106014097455539 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 184794382565 174022553600 [41, 43] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 234873660240115 226805769388800 [43] := branch (takeCase (fun _ => quick 968725406644469 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 5728625859515 5400137366400 [41, 43] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 177587401644965 167409696563200 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 5505209450993915 5189706031664000 [41, 43] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [31, 41, 43] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1 : certified 143954824018135 139235445135360 [43] := branch (takeCase (fun _ => quick 425480577011465 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 3511093268735 3315129646080 [41, 43] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 108843891330785 102872616829920 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 3374160631254335 3189154719528960 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 104598979568884385 98863899903199200 [41, 43] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [31, 41, 43] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1_1 : certified 2735141656344565 2645838904934400 [43] := branch (takeCase (fun _ => quick 11643265937068019 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1 : certified 66710772105965 62996164403200 [41, 43] := branch (takeCase row_7_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 2068033935284915 1954849726636800 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 64109051993832365 60602310155878400 [41, 43] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [31, 41, 43] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 1267504670013335 1196935824788480 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 39292644770413385 37142414812967520 [41, 43] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [31, 41, 43] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 24082588730253365 22741789372108800 [41, 43] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [31, 41, 43] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 31, 41, 43] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 98495405907145 95016314373120 [43] := branch (takeCase (fun _ => quick 451339729366679 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 2402326973345 2262293199360 [41, 43] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2_1 : certified 3053357583121495 2948475005390880 [43] := branch (takeCase (fun _ => quick 22093132511902601 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2 : certified 74472136173695 70201785842640 [41, 43] := branch (takeCase row_8_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 2308636221384545 2176326057784320 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 71567722862920895 67466178487976400 [41, 43] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [31, 41, 43] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1871412712235755 1810060788807936 [43] := branch (takeCase (fun _ => quick 45329533759162349 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 45644212493555 43096685447808 [41, 43] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 1414970587300205 1337344020302292 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 43864088206306355 41459011400791296 [41, 43] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [31, 41, 43] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 867240037377545 818950138168320 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 26884441158703895 25413046475035680 [41, 43] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [31, 41, 43] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 16477560710173355 15560165739858048 [41, 43] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [31, 41, 43] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 31, 41, 43] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 1280440276792885 1235212086958080 [43] := branch (takeCase (fun _ => quick 5597099552955443 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 31230250653485 29409811594240 [41, 43] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 968137770258035 912623216033760 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 30012270877999085 28292238753658880 [41, 43] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [31, 41, 43] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 593374762416215 560256910870272 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 18394617634902665 17385472265443128 [41, 43] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [31, 41, 43] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 11274120485908085 10646351797114880 [41, 43] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [31, 41, 43] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_9_5 : certified 131288951464929635 120105075267814560 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 31, 41, 43] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (takeCase row_9_5 (capEnd (by decide)))))))

private lemma row_10_1_1 : certified 405993258495305 382327550727680 [41, 43] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 12585791013354455 11864101808518320 [41, 43] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [31, 41, 43] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 7713871911410795 7283339841362304 [41, 43] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [31, 41, 43] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3_1 : certified 146563566316805105 138402573363420160 [41, 43] := branch (capEnd (by decide))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [31, 41, 43] := branch (takeCase row_10_3_1 (capEnd (by decide)))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 31, 41, 43] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 5277912360438965 4970258159462400 [41, 43] := branch (capEnd (by decide))

private lemma row_11_1_2 : certified 163615283173607915 154233323510817600 [41, 43] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [31, 41, 43] := branch (takeCase row_11_1_1 (takeCase row_11_1_2 (capEnd (by decide))))

private lemma row_11_2_1 : certified 100280334848340335 94683417937758720 [41, 43] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [31, 41, 43] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 31, 41, 43] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 68612860685706545 64613356073013760 [41, 43] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [31, 41, 43] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 31, 41, 43] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [31, 41, 43] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 31, 41, 43] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 31, 41, 43] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 31, 41, 43] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def start : Finset ℕ := {1,3,5,13,15,19,31,39,41}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 167 at hi
  have u : i ≤ 136 := by omega
  interval_cases i
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{1,31},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{1,3,31},by decide,by decide⟩
  · exact ⟨{5,31},by decide,by decide⟩
  · exact ⟨{1,5,31},by decide,by decide⟩
  · exact ⟨{1,3,15,19},by decide,by decide⟩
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
  · exact ⟨{19,31},by decide,by decide⟩
  · exact ⟨{1,19,31},by decide,by decide⟩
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
  · exact ⟨{1,3,19,39},by decide,by decide⟩
  · exact ⟨{3,19,41},by decide,by decide⟩
  · exact ⟨{1,3,19,41},by decide,by decide⟩
  · exact ⟨{5,19,41},by decide,by decide⟩
  · exact ⟨{1,5,19,41},by decide,by decide⟩
  · exact ⟨{13,15,39},by decide,by decide⟩
  · exact ⟨{1,13,15,39},by decide,by decide⟩
  · exact ⟨{13,15,41},by decide,by decide⟩
  · exact ⟨{31,39},by decide,by decide⟩
  · exact ⟨{1,31,39},by decide,by decide⟩
  · exact ⟨{31,41},by decide,by decide⟩
  · exact ⟨{1,31,41},by decide,by decide⟩
  · exact ⟨{1,3,31,39},by decide,by decide⟩
  · exact ⟨{3,31,41},by decide,by decide⟩
  · exact ⟨{1,3,31,41},by decide,by decide⟩
  · exact ⟨{5,31,41},by decide,by decide⟩
  · exact ⟨{1,5,31,41},by decide,by decide⟩
  · exact ⟨{1,3,5,31,39},by decide,by decide⟩
  · exact ⟨{39,41},by decide,by decide⟩
  · exact ⟨{1,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,13,19,41},by decide,by decide⟩
  · exact ⟨{3,39,41},by decide,by decide⟩
  · exact ⟨{1,3,39,41},by decide,by decide⟩
  · exact ⟨{5,39,41},by decide,by decide⟩
  · exact ⟨{1,5,39,41},by decide,by decide⟩
  · exact ⟨{15,31,41},by decide,by decide⟩
  · exact ⟨{1,15,31,41},by decide,by decide⟩
  · exact ⟨{19,31,39},by decide,by decide⟩
  · exact ⟨{1,19,31,39},by decide,by decide⟩
  · exact ⟨{19,31,41},by decide,by decide⟩
  · exact ⟨{1,19,31,41},by decide,by decide⟩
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
  · exact ⟨{1,3,19,39,41},by decide,by decide⟩
  · exact ⟨{5,19,39,41},by decide,by decide⟩
  · exact ⟨{1,5,19,39,41},by decide,by decide⟩
  · exact ⟨{15,19,31,41},by decide,by decide⟩
  · exact ⟨{1,15,19,31,41},by decide,by decide⟩
  · exact ⟨{13,15,39,41},by decide,by decide⟩
  · exact ⟨{1,13,15,39,41},by decide,by decide⟩
  · exact ⟨{1,3,15,19,31,41},by decide,by decide⟩
  · exact ⟨{31,39,41},by decide,by decide⟩
  · exact ⟨{1,31,39,41},by decide,by decide⟩
  · exact ⟨{1,13,19,39,41},by decide,by decide⟩
  · exact ⟨{3,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,31,39,41},by decide,by decide⟩
  · exact ⟨{5,31,39,41},by decide,by decide⟩
  · exact ⟨{1,5,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,15,19,39,41},by decide,by decide⟩
  · exact ⟨{3,5,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,13,19,39,41},by decide,by decide⟩
  · exact ⟨{3,5,15,19,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,19,39,41},by decide,by decide⟩
  · exact ⟨{13,31,39,41},by decide,by decide⟩
  · exact ⟨{1,13,31,39,41},by decide,by decide⟩
  · exact ⟨{15,31,39,41},by decide,by decide⟩
  · exact ⟨{1,15,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,13,31,39,41},by decide,by decide⟩
  · exact ⟨{3,15,31,39,41},by decide,by decide⟩
  · exact ⟨{19,31,39,41},by decide,by decide⟩
  · exact ⟨{1,19,31,39,41},by decide,by decide⟩
  · exact ⟨{1,5,15,31,39,41},by decide,by decide⟩
  · exact ⟨{3,19,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,19,31,39,41},by decide,by decide⟩
  · exact ⟨{5,19,31,39,41},by decide,by decide⟩
  · exact ⟨{1,5,19,31,39,41},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 31, 39, 41, 43, 57, 65, 93, 95, 123, 129, 155, 195, 205, 215, 247, 285, 403, 465, 533, 559, 589, 615, 645, 741, 779, 817, 1209, 1235, 1271, 1333, 1599, 1677, 1763, 1767, 2015, 2337, 2451, 2665, 2795, 2945, 3705, 3813, 3895, 3999, 4085, 5289, 6045, 6355, 6665, 7657, 7995, 8385, 8815, 8835, 10127, 10621, 11685, 12255, 16523, 17329, 19065, 19995, 22919, 22971, 24149, 25327, 26445, 30381, 31863, 33497, 38285, 49569, 50635, 51987, 53105, 54653, 68757, 72447, 75981, 82615, 86645, 100491, 114595, 114855, 120745, 126635, 151905, 159315, 163959, 167485, 247845, 259935, 273265, 313937, 329251, 343785, 362235, 379905, 435461, 502455, 710489, 819795, 941811, 987753, 1038407, 1306383, 1569685, 1646255, 2131467, 2177305, 3115221, 3552445, 4709055, 4938765, 5192035, 6531915, 10657335, 13499291, 15576105, 40497873, 67496455]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 202489365 39 31 194904555 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*31^f*41^g*43^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*31^f*41^g*43^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 31 f*geomSum 41 g*geomSum 43 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 202489365 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 31)) (Nat.le_self_pow hg.ne' 41)) (Nat.le_self_pow hh.ne' 43))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 45^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 45^8 ≤ m := by
      rw [show 45^8=45^7*45 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 202489365*45^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 45 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 45) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=43) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*31^f*41^g*43^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*31^f*41^g) (43^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*31^f) (41^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (31^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 31),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 202489365 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*31^(f-1)*41^(g-1)*43^(h-1)*m
  have en : 3*N*m = 202489365*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (40497873*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 202489365*M = 40497873*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (40497873*M) := (show Odd 40497873 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 31 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (41, 1, false), (43, 1, false)] 45 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*31^e4*41^e5*43^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := caseK
