import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private lemma z_1_1_1_1_11_73 : safe 86720465 85155840 1 73 19 :=
  scan_sound 86720465 85155840 1 73 [(332908621,42),(3,0),(7,0),(557271163,36),(3,0),(496762775,32),(5,0),(3,0),(812316413,28),(7,0),(3,0),(5,0),(459478549,24),(3,0),(987965009,22),(65,0),(3,0),(1300247327,20),(621080233,19)] (by decide)
private lemma b_1_1_1_1_11 : barrier 86720465 85155840 1 := block (n:=19) z_1_1_1_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_73 : safe 86720465 85155840 2 73 19 :=
  scan_sound 86720465 85155840 2 73 [(81001295845,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(72283854661,0),(7,0),(3,0),(5,0),(72267104821,0),(3,0),(167165636989,0),(127595182789,0),(3,0),(65,0),(180640922029,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 86720465 85155840 2 := block (n:=19) z_1_1_1_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_73 : safe 86720465 85155840 3 73 19 :=
  scan_sound 86720465 85155840 3 73 [(65,0),(3,0),(7,0),(2416858455643,0),(3,0),(65,0),(5,0),(3,0),(7584124776653,0),(7,0),(3,0),(5,0),(14379832533589,0),(3,0),(16782022631225,0),(65,0),(3,0),(19375229198999,0),(65,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 86720465 85155840 3 := block (n:=19) z_1_1_1_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_73 : safe 86720465 85155840 4 73 19 :=
  scan_sound 86720465 85155840 4 73 [(206222889959125,0),(3,0),(7,0),(167208251290165,0),(3,0),(141940916304805,0),(5,0),(3,0),(782412855018901,0),(7,0),(3,0),(5,0),(348200701433461,0),(3,0),(1081000056828997,0),(1363426734906517,0),(3,0),(1579567646622085,0),(315919282524325,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 86720465 85155840 4 := block (n:=19) z_1_1_1_1_14_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_73 : safe 86720465 85155840 5 73 19 :=
  scan_sound 86720465 85155840 5 73 [(1474688494076461,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(66883260076009373,0),(7,0),(3,0),(5,0),(25097294425292437,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(216813901973995033,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 86720465 85155840 5 := block (n:=19) z_1_1_1_1_15_73 (by decide)
private lemma b_1_1_1_1_16 : barrier 86720465 85155840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 86720465 85155840 [] := by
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
private lemma z_1_1_1_1_21_73 : safe 6157153015 6047247360 1 73 20 :=
  scan_sound 6157153015 6047247360 1 73 [(54040080587,0),(3,0),(7,0),(88638153773,0),(3,0),(45139471921,0),(5,0),(3,0),(1491473563,0),(7,0),(3,0),(5,0),(114907093187,0),(3,0),(16977238183,0),(65,0),(3,0),(80182581865,0),(119277830543,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 6157153015 6047247360 1 := block (n:=20) z_1_1_1_1_21_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_73 : safe 6157153015 6047247360 2 73 20 :=
  scan_sound 6157153015 6047247360 2 73 [(4421924239475,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(3156516808211,0),(7,0),(3,0),(5,0),(4504588421027,0),(3,0),(7377366805019,0),(1858932474515,0),(3,0),(65,0),(10855526043755,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 6157153015 6047247360 2 := block (n:=20) z_1_1_1_1_22_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_73 : safe 6157153015 6047247360 3 73 20 :=
  scan_sound 6157153015 6047247360 3 73 [(65,0),(3,0),(7,0),(10914445913933,0),(3,0),(65,0),(5,0),(3,0),(823777613575243,0),(7,0),(3,0),(5,0),(289444917662339,0),(3,0),(941980233458815,0),(65,0),(3,0),(1149418184344369,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 6157153015 6047247360 3 := block (n:=20) z_1_1_1_1_23_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_73 : safe 6157153015 6047247360 4 73 20 :=
  scan_sound 6157153015 6047247360 4 73 [(9338786289402371,0),(3,0),(7,0),(15204466529263523,0),(3,0),(29276787533130419,0),(5,0),(3,0),(40012964251846979,0),(7,0),(3,0),(5,0),(39856034344837475,0),(3,0),(62605449545183507,0),(43386145303866947,0),(3,0),(54812877309423059,0),(157224898233623987,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 6157153015 6047247360 4 := block (n:=20) z_1_1_1_1_24_73 (by decide)
private lemma b_1_1_1_1_25 : barrier 6157153015 6047247360 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 6157153015 6047247360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 6157153015 6047247360 [] := by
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

private lemma row_1_1_1_1 : certified 1221415 1182720 [71] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 66919060357 (by decide)) (takeCase (fun _ => quick 5928993078227 (by decide)) (takeCase (fun _ => quick 379100934837781 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_73 : safe 3728979995 3663636480 1 73 21 :=
  scan_sound 3728979995 3663636480 1 73 [(46108845415,0),(3,0),(7,0),(42087506161,0),(3,0),(11668216901,0),(5,0),(3,0),(4015364471,0),(7,0),(3,0),(5,0),(22991942335,0),(3,0),(1231288691,0),(65,0),(3,0),(12338047709,0),(18134814331,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 3728979995 3663636480 1 := block (n:=21) z_1_1_1_2_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_73 : safe 3728979995 3663636480 2 73 21 :=
  scan_sound 3728979995 3663636480 2 73 [(3913194641455,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(5285141239375,0),(7,0),(3,0),(5,0),(5527939305247,0),(3,0),(715792447735,0),(3093707094223,0),(3,0),(65,0),(3996003932551,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 3728979995 3663636480 2 := block (n:=21) z_1_1_1_2_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_73 : safe 3728979995 3663636480 3 73 21 :=
  scan_sound 3728979995 3663636480 3 73 [(65,0),(3,0),(7,0),(251128683680401,0),(3,0),(65,0),(5,0),(3,0),(308131932454631,0),(7,0),(3,0),(5,0),(178203458209663,0),(3,0),(722187578902571,0),(65,0),(3,0),(790439922746693,0),(65,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 3728979995 3663636480 3 := block (n:=21) z_1_1_1_2_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_73 : safe 3728979995 3663636480 4 73 21 :=
  scan_sound 3728979995 3663636480 4 73 [(19915428592006399,0),(3,0),(7,0),(24643266955755295,0),(3,0),(14868402639254383,0),(5,0),(3,0),(235252878840127,0),(7,0),(3,0),(5,0),(16924010886157279,0),(3,0),(42642485711013199,0),(64605397080477247,0),(3,0),(81086485960867087,0),(69036446873600623,0),(3,0),(27705281178874399,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 3728979995 3663636480 4 := block (n:=21) z_1_1_1_2_14_73 (by decide)
private lemma b_1_1_1_2_15 : barrier 3728979995 3663636480 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 3728979995 3663636480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 3728979995 3663636480 [] := by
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

private lemma row_1_1_1_2 : certified 52520845 50883840 [71] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 34148504105 (by decide)) (takeCase (fun _ => quick 1269608071951 (by decide)) (takeCase (fun _ => quick 63887365349369 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 2258396335 2188032000 [71] := branch (takeCase (fun _ => quick 27231400093 (by decide)) (takeCase (fun _ => quick 1088661349883 (by decide)) (takeCase (fun _ => quick 67382416294573 (by decide)) (takeCase (fun _ => quick 9471401506726763 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 97111042405 94085402880 [71] := branch (takeCase (fun _ => quick 943308914263 (by decide)) (takeCase (fun _ => quick 84099663343985 (by decide)) (takeCase (fun _ => quick 4850130962941063 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 4175774823415 4045672350720 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 179558317406845 173963911107840 [71] := branch (takeCase (fun _ => quick 1987813578770959 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [43, 71] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_73 : safe 1994570695 1962132480 1 73 25 :=
  scan_sound 1994570695 1962132480 1 73 [(20295818555,0),(3,0),(7,0),(395,0),(3,0),(4375653505,0),(5,0),(3,0),(28922585611,0),(7,0),(3,0),(5,0),(12126669491,0),(3,0),(26185612759,0),(65,0),(3,0),(38646567481,0),(32004255551,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1994570695 1962132480 1 := block (n:=25) z_1_1_2_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_73 : safe 1994570695 1962132480 2 73 25 :=
  scan_sound 1994570695 1962132480 2 73 [(763348658531,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(125985228035,0),(7,0),(3,0),(5,0),(1977218251667,0),(3,0),(1337613793163,0),(1700857755011,0),(3,0),(65,0),(4573963223771,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1994570695 1962132480 2 := block (n:=25) z_1_1_2_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_73 : safe 1994570695 1962132480 3 73 25 :=
  scan_sound 1994570695 1962132480 3 73 [(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(180207185547451,0),(7,0),(3,0),(5,0),(264835503720563,0),(3,0),(155578547277103,0),(65,0),(3,0),(430985171632513,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1994570695 1962132480 3 := block (n:=25) z_1_1_2_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_73 : safe 1994570695 1962132480 4 73 25 :=
  scan_sound 1994570695 1962132480 4 73 [(4747458417813491,0),(3,0),(7,0),(395,0),(3,0),(4772653864328099,0),(5,0),(3,0),(21611149960590131,0),(7,0),(3,0),(5,0),(13582790284900691,0),(3,0),(21724721663399939,0),(25184362225599539,0),(3,0),(46004140247072963,0),(8756501981076131,0),(3,0),(39613302846459539,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1994570695 1962132480 4 := block (n:=25) z_1_1_2_1_14_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_73 : safe 1994570695 1962132480 5 73 1 :=
  scan_sound 1994570695 1962132480 5 73 [(362056849483744859,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1994570695 1962132480 5 := block (n:=1) z_1_1_2_1_15_73 (by decide)
private lemma b_1_1_2_1_16 : barrier 1994570695 1962132480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1994570695 1962132480 [] := by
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

private lemma row_1_1_2_1 : certified 28092545 27251840 [71] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 9154307093 (by decide)) (takeCase (fun _ => quick 618630553283 (by decide)) (takeCase (fun _ => quick 134134486844709 (by decide)) (takeCase (fun _ => quick 6089300505586355 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_73 : safe 85766539885 84416290560 1 73 27 :=
  scan_sound 85766539885 84416290560 1 73 [(416035476785,0),(3,0),(7,0),(395,0),(3,0),(1133590432771,0),(5,0),(3,0),(1239280154017,0),(7,0),(3,0),(5,0),(704372722073,0),(3,0),(626662803205,0),(65,0),(3,0),(1280738453803,0),(1812682368317,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 85766539885 84416290560 1 := block (n:=27) z_1_1_2_2_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_73 : safe 85766539885 84416290560 2 73 27 :=
  scan_sound 85766539885 84416290560 2 73 [(62616452353193,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(69477339354761,0),(7,0),(3,0),(5,0),(158742958126649,0),(3,0),(94137389317409,0),(162447120700937,0),(3,0),(65,0),(178252101755921,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 85766539885 84416290560 2 := block (n:=27) z_1_1_2_2_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_73 : safe 85766539885 84416290560 3 73 27 :=
  scan_sound 85766539885 84416290560 3 73 [(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(11373190790084017,0),(7,0),(3,0),(5,0),(3047202930755801,0),(3,0),(4865958052241677,0),(65,0),(3,0),(20214579851039491,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 85766539885 84416290560 3 := block (n:=27) z_1_1_2_2_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_73 : safe 85766539885 84416290560 4 73 5 :=
  scan_sound 85766539885 84416290560 4 73 [(394297507713536345,0),(3,0),(7,0),(395,0),(3,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 85766539885 84416290560 4 := block (n:=5) z_1_1_2_2_14_73 (by decide)
private lemma b_1_1_2_2_15 : barrier 85766539885 84416290560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 85766539885 84416290560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 85766539885 84416290560 [] := by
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

private lemma row_1_1_2_2 : certified 1207979435 1172448480 [71] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 714875859391 (by decide)) (takeCase (fun _ => quick 53322985422281 (by decide)) (takeCase (fun _ => quick 4182522070410223 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 51943115705 50415904000 [71] := branch (takeCase (fun _ => quick 248336458091 (by decide)) (takeCase (fun _ => quick 16860871794621 (by decide)) (takeCase (fun _ => quick 2462982527052251 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 2233553975315 2167884491360 [71] := branch (takeCase (fun _ => quick 10729933332161 (by decide)) (takeCase (fun _ => quick 1711589064204951 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 96042820938545 93219033747840 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [43, 71] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_73 : safe 45875125985 45132595200 1 73 26 :=
  scan_sound 45875125985 45132595200 1 73 [(350048953981,0),(3,0),(7,0),(460346119627,0),(3,0),(661322415911,0),(5,0),(3,0),(709843876397,0),(7,0),(3,0),(5,0),(117711802309,0),(3,0),(375623344193,0),(65,0),(3,0),(27074867759,0),(435504237337,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 45875125985 45132595200 1 := block (n:=26) z_1_1_3_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_73 : safe 45875125985 45132595200 2 73 26 :=
  scan_sound 45875125985 45132595200 2 73 [(39733225806997,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(60516384075253,0),(7,0),(3,0),(5,0),(1947405474277,0),(3,0),(63673477606573,0),(31628401957237,0),(3,0),(65,0),(76357663769053,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 45875125985 45132595200 2 := block (n:=26) z_1_1_3_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_73 : safe 45875125985 45132595200 3 73 26 :=
  scan_sound 45875125985 45132595200 3 73 [(65,0),(3,0),(7,0),(3271076470533547,0),(3,0),(65,0),(5,0),(3,0),(5866357776008957,0),(7,0),(3,0),(5,0),(7974299552700421,0),(3,0),(1580199854662313,0),(65,0),(3,0),(285889423995431,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 45875125985 45132595200 3 := block (n:=26) z_1_1_3_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_73 : safe 45875125985 45132595200 4 73 11 :=
  scan_sound 45875125985 45132595200 4 73 [(169859356566850693,0),(3,0),(7,0),(307954306430855653,0),(3,0),(116346054661844053,0),(5,0),(3,0),(83459761945118533,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 45875125985 45132595200 4 := block (n:=11) z_1_1_3_1_14_73 (by decide)
private lemma b_1_1_3_1_15 : barrier 45875125985 45132595200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 45875125985 45132595200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 45875125985 45132595200 [] := by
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

private lemma row_1_1_3_1 : certified 646128535 626841600 [71] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 24920039603 (by decide)) (takeCase (fun _ => quick 24346788677173 (by decide)) (takeCase (fun _ => quick 1230249872900003 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 27783527005 26968435200 [71] := branch (takeCase (fun _ => quick 166072464751 (by decide)) (takeCase (fun _ => quick 25541978955161 (by decide)) (takeCase (fun _ => quick 1836934796747551 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1194691661215 1159656960000 [71] := branch (takeCase (fun _ => quick 908651411917 (by decide)) (takeCase (fun _ => quick 1183274493662027 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 51371741432245 49865263526400 [71] := branch (takeCase (fun _ => quick 627190658906599 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [43, 71] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 14860956305 14417406080 [71] := branch (takeCase (fun _ => quick 12254540195 (by decide)) (takeCase (fun _ => quick 3504617586885 (by decide)) (takeCase (fun _ => quick 312773782812563 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 639021121115 620276129760 [71] := branch (takeCase (fun _ => quick 5892718479209 (by decide)) (takeCase (fun _ => quick 454340035593775 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 27477908207945 26672201248000 [71] := branch (takeCase (fun _ => quick 291122345934779 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [43, 71] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 341801995015 331600389120 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 14697485785645 14266353104640 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 631991888782735 613460719872000 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [43, 71] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7861445885345 7626808999040 [71] := branch (takeCase (fun _ => quick 13000423278707 (by decide)) (takeCase (fun _ => quick 3279302778729205 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 338042173069835 328126123526880 [71] := branch (takeCase (fun _ => quick 3627290208730073 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [43, 71] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 180813255362935 175416607027200 [71] := branch (takeCase (fun _ => quick 243892459347973 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [43, 71] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [43, 71] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [43, 71] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 43, 71] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_73 : safe 1647688835 1622218752 1 73 28 :=
  scan_sound 1647688835 1622218752 1 73 [(75619324447,0),(3,0),(7,0),(19566768889,0),(3,0),(70691150573,0),(5,0),(3,0),(10369019567,0),(7,0),(3,0),(5,0),(156717651511,0),(3,0),(103482729611,0),(13,0),(3,0),(93222648389,0),(7930668499,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1647688835 1622218752 1 := block (n:=28) z_1_2_1_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_73 : safe 1647688835 1622218752 2 73 28 :=
  scan_sound 1647688835 1622218752 2 73 [(2039587075879,0),(3,0),(7,0),(43,0),(3,0),(19,0),(5,0),(3,0),(10988752924231,0),(7,0),(3,0),(5,0),(13304294405527,0),(3,0),(12804410173999,0),(1271896243399,0),(3,0),(13,0),(10059317294911,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1647688835 1622218752 2 := block (n:=28) z_1_2_1_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_73 : safe 1647688835 1622218752 3 73 28 :=
  scan_sound 1647688835 1622218752 3 73 [(65,0),(3,0),(7,0),(84077386973593,0),(3,0),(65,0),(5,0),(3,0),(68591034279839,0),(7,0),(3,0),(5,0),(182572162830583,0),(3,0),(1282281224774915,0),(65,0),(3,0),(279575777971181,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1647688835 1622218752 3 := block (n:=28) z_1_2_1_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_73 : safe 1647688835 1622218752 4 73 28 :=
  scan_sound 1647688835 1622218752 4 73 [(34504698165707383,0),(3,0),(7,0),(4932900721747351,0),(3,0),(57007281426404455,0),(5,0),(3,0),(51844473260032183,0),(7,0),(3,0),(5,0),(128490345702897751,0),(3,0),(25159189531614535,0),(113537434227846583,0),(3,0),(173839803130706695,0),(43084311994424167,0),(3,0),(237920409206145175,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1647688835 1622218752 4 := block (n:=28) z_1_2_1_1_14_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_73 : safe 1647688835 1622218752 5 73 2 :=
  scan_sound 1647688835 1622218752 5 73 [(1018413843713825983,0),(3,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1647688835 1622218752 5 := block (n:=2) z_1_2_1_1_15_73 (by decide)
private lemma b_1_2_1_1_16 : barrier 1647688835 1622218752 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1647688835 1622218752 [] := by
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

private lemma row_1_2_1_1 : certified 23206885 22530816 [71] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 18730767089 (by decide)) (takeCase (fun _ => quick 254356201735 (by decide)) (takeCase (fun _ => quick 82683729218369 (by decide)) (takeCase (fun _ => quick 4792985440728631 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_73 : safe 70850619905 69792274944 1 73 31 :=
  scan_sound 70850619905 69792274944 1 73 [(4943746842589,0),(3,0),(7,0),(719979365227,0),(3,0),(5155350644039,0),(5,0),(3,0),(831991792013,0),(7,0),(3,0),(5,0),(5468956161061,0),(3,0),(1338468340001,0),(13,0),(3,0),(2864070514511,0),(1317067663609,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(709093005527,0),(7,0)] (by decide)
private lemma b_1_2_1_2_11 : barrier 70850619905 69792274944 1 := block (n:=31) z_1_2_1_2_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_73 : safe 70850619905 69792274944 2 73 31 :=
  scan_sound 70850619905 69792274944 2 73 [(127985489829109,0),(3,0),(7,0),(43,0),(3,0),(19,0),(5,0),(3,0),(289215204481621,0),(7,0),(3,0),(5,0),(313029405111877,0),(3,0),(683943686994445,0),(719753778085333,0),(3,0),(13,0),(772927592501053,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(455841136732189,0),(7,0)] (by decide)
private lemma b_1_2_1_2_12 : barrier 70850619905 69792274944 2 := block (n:=31) z_1_2_1_2_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_73 : safe 70850619905 69792274944 3 73 31 :=
  scan_sound 70850619905 69792274944 3 73 [(65,0),(3,0),(7,0),(5890641678737227,0),(3,0),(65,0),(5,0),(3,0),(6237138737094749,0),(7,0),(3,0),(5,0),(11816460392431717,0),(3,0),(48324999491326601,0),(65,0),(3,0),(9388641709080647,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(83798567155367135,0),(7,0)] (by decide)
private lemma b_1_2_1_2_13 : barrier 70850619905 69792274944 3 := block (n:=31) z_1_2_1_2_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_14_73 : safe 70850619905 69792274944 4 73 7 :=
  scan_sound 70850619905 69792274944 4 73 [(1919780149320305893,0),(3,0),(7,0),(534911121581830213,0),(3,0),(1355445512920805557,0),(5,0)] (by decide)
private lemma b_1_2_1_2_14 : barrier 70850619905 69792274944 4 := block (n:=7) z_1_2_1_2_14_73 (by decide)
private lemma b_1_2_1_2_15 : barrier 70850619905 69792274944 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_2_16 : barrier 70850619905 69792274944 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_2_1 : certified 70850619905 69792274944 [] := by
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

private lemma row_1_2_1_2 : certified 997896055 969337152 [71] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ => quick 2509690231187 (by decide)) (takeCase (fun _ => quick 301841869531285 (by decide)) (takeCase (fun _ => quick 405790812781955 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 42909530365 41682009600 [71] := branch (takeCase (fun _ => quick 281768497807 (by decide)) (takeCase (fun _ => quick 30239746091897 (by decide)) (takeCase (fun _ => quick 1827528740760127 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1845109805695 1792326924864 [71] := branch (takeCase (fun _ => quick 117955493981485 (by decide)) (takeCase (fun _ => quick 1665344635918571 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 79339721644885 77070058281216 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [43, 71] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_73 : safe 37896843205 37378623744 1 73 37 :=
  scan_sound 37896843205 37378623744 1 73 [(230327890745,0),(3,0),(7,0),(395,0),(3,0),(1207747279771,0),(5,0),(3,0),(541707640105,0),(7,0),(3,0),(5,0),(1367914119905,0),(3,0),(295264327597,0),(13,0),(3,0),(2814864537091,0),(792093359525,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(583742133739,0),(7,0),(3,0),(23,0),(871762974947,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 37896843205 37378623744 1 := block (n:=37) z_1_2_2_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_73 : safe 37896843205 37378623744 2 73 37 :=
  scan_sound 37896843205 37378623744 2 73 [(0,0),(3,0),(7,0),(3397,0),(3,0),(19,0),(5,0),(3,0),(90057910954577,0),(7,0),(3,0),(5,0),(273041442512513,0),(3,0),(216805602661289,0),(281485294062545,0),(3,0),(13,0),(16400708270105,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(172317628842617,0),(7,0),(3,0),(200084854998257,0),(13,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 37896843205 37378623744 2 := block (n:=37) z_1_2_2_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_73 : safe 37896843205 37378623744 3 73 37 :=
  scan_sound 37896843205 37378623744 3 73 [(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(3919949333976505,0),(7,0),(3,0),(5,0),(2687147237275169,0),(3,0),(6563450309872117,0),(65,0),(3,0),(1118382406533787,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(4215234781480531,0),(7,0),(3,0),(115,0),(17553542827373627,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 37896843205 37378623744 3 := block (n:=37) z_1_2_2_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_73 : safe 37896843205 37378623744 4 73 13 :=
  scan_sound 37896843205 37378623744 4 73 [(0,0),(3,0),(7,0),(79,0),(3,0),(416958024806398001,0),(5,0),(3,0),(1729826467339245665,0),(7,0),(3,0),(5,0),(3033439992377781185,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 37896843205 37378623744 4 := block (n:=13) z_1_2_2_1_14_73 (by decide)
private lemma b_1_2_2_1_15 : barrier 37896843205 37378623744 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 37896843205 37378623744 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 37896843205 37378623744 [] := by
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

private lemma row_1_2_2_1 : certified 533758355 519147552 [71] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 1365267291895 (by decide)) (takeCase (fun _ => quick 139472805397649 (by decide)) (takeCase (fun _ => quick 114269372805031 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 22951609265 22335143544 [71] := branch (takeCase (fun _ => quick 1019978356547 (by decide)) (takeCase (fun _ => quick 111902424765757 (by decide)) (takeCase (fun _ => quick 5584119702097331 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 986919198395 960422971200 [71] := branch (takeCase (fun _ => quick 4917317203529 (by decide)) (takeCase (fun _ => quick 185401131845359 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 42437525530985 41298199560408 [71] := branch (takeCase (fun _ => quick 2374740548923739 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [43, 71] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_3_1 : certified 12276442165 11941332480 [71] := branch (takeCase (fun _ => quick 124824602215 (by decide)) (takeCase (fun _ => quick 10098877912289 (by decide)) (takeCase (fun _ => quick 196023617386903 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 527887013095 513748690560 [71] := branch (takeCase (fun _ => quick 1261665767605 (by decide)) (takeCase (fun _ => quick 340335032823203 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 22699141563085 22091465088000 [71] := branch (takeCase (fun _ => quick 100110350416543 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [43, 71] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 282358169795 274651585824 [71] := branch (takeCase (fun _ => quick 568842537521 (by decide)) (takeCase (fun _ => quick 45190131900871 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 12141401301185 11816260271928 [71] := branch (takeCase (fun _ => quick 148157855522963 (by decide)) (takeCase (fun _ => quick 8461696954054861 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 522080255950955 508105433774400 [71] := branch (takeCase (fun _ => quick 6076706304347321 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [43, 71] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6494237905285 6316987412736 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 279252229927255 271774026643392 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [43, 71] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 149367471821555 145290711431712 [71] := branch (takeCase (fun _ => quick 7228972391094305 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [43, 71] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [43, 71] := branch (capEnd (by decide))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [43, 71] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 43, 71] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_73 : safe 31306087865 30826414080 1 73 29 :=
  scan_sound 31306087865 30826414080 1 73 [(438039449413,0),(3,0),(7,0),(461584882243,0),(3,0),(306823387391,0),(5,0),(3,0),(449899659893,0),(7,0),(3,0),(5,0),(427159006669,0),(3,0),(193907538089,0),(65,0),(3,0),(220717348679,0),(440880159553,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(262272290515,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 31306087865 30826414080 1 := block (n:=29) z_1_3_1_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_73 : safe 31306087865 30826414080 2 73 29 :=
  scan_sound 31306087865 30826414080 2 73 [(16836715892509,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(27591024193405,0),(7,0),(3,0),(5,0),(23383283258605,0),(3,0),(3209026746613,0),(40876822071037,0),(3,0),(65,0),(37396654737829,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(68093875832749,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 31306087865 30826414080 2 := block (n:=29) z_1_3_1_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_73 : safe 31306087865 30826414080 3 73 29 :=
  scan_sound 31306087865 30826414080 3 73 [(65,0),(3,0),(7,0),(2217679627298083,0),(3,0),(65,0),(5,0),(3,0),(2872973108995013,0),(7,0),(3,0),(5,0),(554311090753549,0),(3,0),(3426173621822801,0),(65,0),(3,0),(2069023661736959,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11774094910595539,0),(3,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 31306087865 30826414080 3 := block (n:=29) z_1_3_1_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_73 : safe 31306087865 30826414080 4 73 15 :=
  scan_sound 31306087865 30826414080 4 73 [(134719928533227661,0),(3,0),(7,0),(104761941431280877,0),(3,0),(29169701491868893,0),(5,0),(3,0),(256057142934483277,0),(7,0),(3,0),(5,0),(154799139538411309,0),(3,0),(468366282021020797,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 31306087865 30826414080 4 := block (n:=15) z_1_3_1_1_14_73 (by decide)
private lemma b_1_3_1_1_15 : barrier 31306087865 30826414080 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 31306087865 30826414080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 31306087865 30826414080 [] := by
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

private lemma row_1_3_1_1 : certified 440930815 428144640 [71] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 252328526699 (by decide)) (takeCase (fun _ => quick 5448126996925 (by decide)) (takeCase (fun _ => quick 1328235014790107 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 18960025045 18419950080 [71] := branch (takeCase (fun _ => quick 172212677767 (by decide)) (takeCase (fun _ => quick 8555405055425 (by decide)) (takeCase (fun _ => quick 439577026111927 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 815281076935 792067584000 [71] := branch (takeCase (fun _ => quick 1548838427413 (by decide)) (takeCase (fun _ => quick 478917031793603 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 35057086308205 34058915842560 [71] := branch (takeCase (fun _ => quick 156701252104639 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [43, 71] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_2_1 : certified 10141408745 9865166080 [71] := branch (takeCase (fun _ => quick 57626331611 (by decide)) (takeCase (fun _ => quick 5760540223181 (by decide)) (takeCase (fun _ => quick 601445679816011 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 436080576035 424426349760 [71] := branch (takeCase (fun _ => quick 4881406298897 (by decide)) (takeCase (fun _ => quick 106837683860455 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 18751464769505 18250557248000 [71] := branch (takeCase (fun _ => quick 77800164740531 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 806312985088715 784774185872320 [71] := branch (takeCase (fun _ => quick 8875754783320217 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [43, 71] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 233252401135 226916659200 [71] := branch (takeCase (fun _ => quick 1561886454493 (by decide)) (takeCase (fun _ => quick 43995250944443 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 10029853248805 9762573542400 [71] := branch (takeCase (fun _ => quick 83403296730391 (by decide)) (takeCase (fun _ => quick 1925941693774001 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 431283689698615 419795819520000 [71] := branch (takeCase (fun _ => quick 3547974592332997 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [43, 71] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5364805226105 5219101000960 [71] := branch (takeCase (fun _ => quick 55287151958315 (by decide)) (takeCase (fun _ => quick 365527694629885 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 230686624722515 224539958973120 [71] := branch (takeCase (fun _ => quick 2194486603613441 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [43, 71] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 123390520200415 120039340861440 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [43, 71] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [43, 71] := branch (capEnd (by decide))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [43, 71] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 43, 71] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 8377685485 8134807296 [71] := branch (takeCase (fun _ => quick 242776033855 (by decide)) (takeCase (fun _ => quick 28777378534217 (by decide)) (takeCase (fun _ => quick 2048512508014831 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 360240475855 349981595712 [71] := branch (takeCase (fun _ => quick 14274338727997 (by decide)) (takeCase (fun _ => quick 849044437536923 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 15490340461765 15049393497600 [71] := branch (takeCase (fun _ => quick 155156503141687 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 666084639855895 647124105278784 [71] := branch (takeCase (fun _ => quick 3276471276337957 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [43, 71] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 192686766155 187439518112 [71] := branch (takeCase (fun _ => quick 9953765806361 (by decide)) (takeCase (fun _ => quick 752567299470783 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 8285530944665 8064159267864 [71] := branch (takeCase (fun _ => quick 169205236418315 (by decide)) (takeCase (fun _ => quick 33741576172298917 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 356277830620595 346763108507200 [71] := branch (takeCase (fun _ => quick 3415629858562529 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [43, 71] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4431795621565 4311447866880 [71] := branch (takeCase (fun _ => quick 4671714402127 (by decide)) (takeCase (fun _ => quick 3446005687552697 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 190567211727295 185490245727360 [71] := branch (takeCase (fun _ => quick 2475594344872813 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [43, 71] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 101931299295995 99163639888544 [71] := branch (takeCase (fun _ => quick 2395302952011401 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [43, 71] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [43, 71] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 43, 71] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 159176024215 154561397760 [71] := branch (takeCase (fun _ => quick 744211448485 (by decide)) (takeCase (fun _ => quick 36928886705075 (by decide)) (takeCase (fun _ => quick 1532283224604469 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6844569041245 6649652862720 [71] := branch (takeCase (fun _ => quick 39042066890863 (by decide)) (takeCase (fun _ => quick 5260013211514265 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 294316468773535 285938585856000 [71] := branch (takeCase (fun _ => quick 3047349572233933 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [43, 71] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3661048556945 3561352206720 [71] := branch (takeCase (fun _ => quick 45336318721187 (by decide)) (takeCase (fun _ => quick 2801346106933189 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 157425087948635 153219084711840 [71] := branch (takeCase (fun _ => quick 788900733978473 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [43, 71] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 84204116809735 81917540812800 [71] := branch (takeCase (fun _ => quick 1096152943412053 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [43, 71] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [43, 71] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 43, 71] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3024344460085 2936666616576 [71] := branch (takeCase (fun _ => quick 186525133918567 (by decide)) (takeCase (fun _ => quick 13000479005534177 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 130046811783655 126343406935872 [71] := branch (takeCase (fun _ => quick 3987165506003893 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [43, 71] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 69559922581955 67665693290272 [71] := branch (takeCase (fun _ => quick 242149349656625 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [43, 71] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [43, 71] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 43, 71] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 57462544741615 55796665774080 [71] := branch (takeCase (fun _ => quick 599660672824285 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [43, 71] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [43, 71] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 43, 71] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [43, 71] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 43, 71] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [43, 71] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 43, 71] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [43, 71] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 43, 71] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 43, 71] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_73 : safe 1127366045 1113108480 1 73 43 :=
  scan_sound 1127366045 1113108480 1 73 [(0,0),(3,0),(7,0),(8157937831,0),(3,0),(15146168627,1),(5,0),(3,0),(14245144241,0),(7,0),(3,0),(5,0),(18486649897,0),(3,0),(20196731477,1),(65,0),(3,0),(463849691,0),(19780535821,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1204160503,0),(3,0),(14103242243,0),(7,0),(3,0),(115,0),(14694542011,0),(3,0),(11,0),(5,0),(3,0),(14246209061,0),(95,0),(3,0),(5,0),(32745159901,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1127366045 1113108480 1 := block (n:=43) z_2_1_1_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_73 : safe 1127366045 1113108480 2 73 43 :=
  scan_sound 1127366045 1113108480 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(1303957777945,0),(7,0),(3,0),(5,0),(1251951069385,0),(3,0),(113128680241,0),(359687327641,0),(3,0),(65,0),(2563288373281,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1811440151689,0),(3,0),(2514667297921,0),(7,0),(3,0),(1627219060921,0),(65,0),(3,0),(11,0),(5,0),(3,0),(2656136797009,0),(1342576468729,0),(3,0),(5,0),(3740987570497,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1127366045 1113108480 2 := block (n:=43) z_2_1_1_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_73 : safe 1127366045 1113108480 3 73 43 :=
  scan_sound 1127366045 1113108480 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(43283639174081,0),(7,0),(3,0),(5,0),(161961173225833,0),(3,0),(48713758074077,0),(65,0),(3,0),(139773847887923,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(284769721990903,0),(3,0),(475562795968427,0),(7,0),(3,0),(115,0),(375826901460691,0),(3,0),(11,0),(5,0),(3,0),(41432902522061,0),(1235,0),(3,0),(5,0),(105092596137973,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1127366045 1113108480 3 := block (n:=43) z_2_1_1_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_73 : safe 1127366045 1113108480 4 73 43 :=
  scan_sound 1127366045 1113108480 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(2627128758963193,0),(5,0),(3,0),(10671396801536425,0),(7,0),(3,0),(5,0),(8204934198754825,0),(3,0),(9888774150000409,0),(14941438538142889,0),(3,0),(24773798619357529,0),(2877260628309241,0),(3,0),(27991875300842953,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(36671190593127817,0),(3,0),(30829685247452089,0),(7,0),(3,0),(27798012963155689,0),(58709100267111385,0),(3,0),(11,0),(5,0),(3,0),(81423270226926937,0),(58972997015997289,0),(3,0),(5,0),(110094111616254265,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1127366045 1113108480 4 := block (n:=43) z_2_1_1_1_14_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_73 : safe 1127366045 1113108480 5 73 5 :=
  scan_sound 1127366045 1113108480 5 73 [(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 1127366045 1113108480 5 := block (n:=5) z_2_1_1_1_15_73 (by decide)
private lemma b_2_1_1_1_16 : barrier 1127366045 1113108480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1127366045 1113108480 [] := by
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

private lemma row_2_1_1_1 : certified 15878395 15459840 [71] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 4588911023 (by decide)) (takeCase (fun _ => quick 308055739225 (by decide)) (takeCase (fun _ => quick 30638842815839 (by decide)) (takeCase (fun _ => quick 2409982247195689 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_73 : safe 48476739935 47888962560 1 73 46 :=
  scan_sound 48476739935 47888962560 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(243712108313,0),(5,0),(3,0),(586933568147,0),(7,0),(3,0),(5,0),(746275907323,0),(3,0),(747065907071,0),(65,0),(3,0),(973173527057,0),(368523568807,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(92307285349,0),(3,0),(707146689929,0),(7,0),(3,0),(115,0),(346177243057,0),(3,0),(11,0),(5,0),(3,0),(175098751727,0),(95,0),(3,0),(5,0),(1084302492439,0),(3,0),(7,0),(815815205161,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 48476739935 47888962560 1 := block (n:=46) z_2_1_1_2_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_73 : safe 48476739935 47888962560 2 73 46 :=
  scan_sound 48476739935 47888962560 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(46752786772171,0),(7,0),(3,0),(5,0),(48154071642331,0),(3,0),(60407895991315,0),(100213922722123,0),(3,0),(65,0),(80541192920803,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(105059004983323,0),(3,0),(151694089096195,0),(7,0),(3,0),(29219065858219,0),(65,0),(3,0),(11,0),(5,0),(3,0),(1355693574259,0),(189567779678059,0),(3,0),(5,0),(160142472761923,0),(3,0),(7,0),(95,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 48476739935 47888962560 2 := block (n:=46) z_2_1_1_2_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_73 : safe 48476739935 47888962560 3 73 46 :=
  scan_sound 48476739935 47888962560 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(6020049636407747,0),(7,0),(3,0),(5,0),(863910039873211,0),(3,0),(5292358901170967,0),(65,0),(3,0),(8867804311745561,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(13776440412899941,0),(3,0),(9500713662551681,0),(7,0),(3,0),(115,0),(23195078981187577,0),(3,0),(11,0),(5,0),(3,0),(5724454613674727,0),(1235,0),(3,0),(5,0),(37205628163567711,0),(3,0),(7,0),(14025657056988769,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 48476739935 47888962560 3 := block (n:=46) z_2_1_1_2_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_73 : safe 48476739935 47888962560 4 73 10 :=
  scan_sound 48476739935 47888962560 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(36535199795337835,0),(5,0),(3,0),(46002530716362619,0),(7,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 48476739935 47888962560 4 := block (n:=10) z_2_1_1_2_14_73 (by decide)
private lemma b_2_1_1_2_15 : barrier 48476739935 47888962560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 48476739935 47888962560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 48476739935 47888962560 [] := by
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

private lemma row_2_1_1_2 : certified 682770985 665124480 [71] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 390307318157 (by decide)) (takeCase (fun _ => quick 13413781023883 (by decide)) (takeCase (fun _ => quick 875415119336093 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 29359152355 28600704000 [71] := branch (takeCase (fun _ => quick 174001905361 (by decide)) (takeCase (fun _ => quick 15709232279591 (by decide)) (takeCase (fun _ => quick 1763135538988321 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1262443551265 1229830623360 [71] := branch (takeCase (fun _ => quick 2804554186483 (by decide)) (takeCase (fun _ => quick 126469553156213 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 54285072704395 52882717155840 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [43, 71] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_73 : safe 25929419035 25647874560 1 73 48 :=
  scan_sound 25929419035 25647874560 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(120954955199,0),(3,0),(481024721011,0),(65,0),(3,0),(66313036765,0),(358470320507,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(418090730273,0),(3,0),(140622872821,0),(7,0),(3,0),(115,0),(621721160957,0),(3,0),(11,0),(5,0),(3,0),(296319087907,0),(95,0),(3,0),(5,0),(181373013803,0),(3,0),(7,0),(317066012693,0),(3,0),(608645627017,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_169 : safe 25929419035 25647874560 1 169 8 :=
  scan_sound 25929419035 25647874560 1 169 [(13,0),(3,0),(270155201467,0),(5,0),(3,0),(410000676517,0),(65,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 25929419035 25647874560 1 := block (n:=56) (join z_2_1_2_1_11_73 z_2_1_2_1_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_73 : safe 25929419035 25647874560 2 73 48 :=
  scan_sound 25929419035 25647874560 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(32970822913055,0),(3,0),(16164498017783,0),(16092422853071,0),(3,0),(65,0),(2911475331719,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(71196581475935,0),(3,0),(33048810133799,0),(7,0),(3,0),(81462094902191,0),(65,0),(3,0),(11,0),(5,0),(3,0),(98207597128919,0),(92979625866095,0),(3,0),(5,0),(72536415708263,0),(3,0),(7,0),(95,0),(3,0),(36601410768719,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_169 : safe 25929419035 25647874560 2 169 8 :=
  scan_sound 25929419035 25647874560 2 169 [(13,0),(3,0),(96197399087879,0),(5,0),(3,0),(65406176015687,0),(1103756450327,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 25929419035 25647874560 2 := block (n:=56) (join z_2_1_2_1_12_73 z_2_1_2_1_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_73 : safe 25929419035 25647874560 3 73 48 :=
  scan_sound 25929419035 25647874560 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(4062778729644671,0),(3,0),(2800935727451947,0),(65,0),(3,0),(6112416987346501,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6050069077173281,0),(3,0),(2973528031436173,0),(7,0),(3,0),(115,0),(594548694321317,0),(3,0),(11,0),(5,0),(3,0),(13959406465490107,0),(1235,0),(3,0),(5,0),(14447460900893651,0),(3,0),(7,0),(15915530258039789,0),(3,0),(6280959891691801,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_169 : safe 25929419035 25647874560 3 169 8 :=
  scan_sound 25929419035 25647874560 3 169 [(13,0),(3,0),(22224185668992259,0),(5,0),(3,0),(2449800835705117,0),(65,0),(3,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 25929419035 25647874560 3 := block (n:=56) (join z_2_1_2_1_13_73 z_2_1_2_1_13_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_73 : safe 25929419035 25647874560 4 73 17 :=
  scan_sound 25929419035 25647874560 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(39426816599167199,0),(3,0),(402557821557328463,0),(119321122186549055,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 25929419035 25647874560 4 := block (n:=17) z_2_1_2_1_14_73 (by decide)
private lemma b_2_1_2_1_15 : barrier 25929419035 25647874560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 25929419035 25647874560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 25929419035 25647874560 [] := by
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

private lemma row_2_1_2_1 : certified 365203085 356220480 [71] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 24743923945 (by decide)) (takeCase (fun _ => quick 25508657888783 (by decide)) (takeCase (fun _ => quick 963586222980793 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 15703732655 15325576560 [71] := branch (takeCase (fun _ => quick 69482666525 (by decide)) (takeCase (fun _ => quick 10575410602315 (by decide)) (takeCase (fun _ => quick 714103625660333 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 675260504165 659007888000 [71] := branch (takeCase (fun _ => quick 9468926885207 (by decide)) (takeCase (fun _ => quick 89960781202417 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 29036201679095 28337347279920 [71] := branch (takeCase (fun _ => quick 155369338523909 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [43, 71] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8399670955 8193715200 [71] := branch (takeCase (fun _ => quick 115719070201 (by decide)) (takeCase (fun _ => quick 1379027992511 (by decide)) (takeCase (fun _ => quick 404726473845961 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 361185851065 352515974400 [71] := branch (takeCase (fun _ => quick 381916375147 (by decide)) (takeCase (fun _ => quick 187888449437117 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 15530991595795 15158373120000 [71] := branch (takeCase (fun _ => quick 152838771388609 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 667832638619185 651810230380800 [71] := branch (takeCase (fun _ => quick 580872206153923 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [43, 71] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 193192431965 188456093760 [71] := branch (takeCase (fun _ => quick 1450795036271 (by decide)) (takeCase (fun _ => quick 120483692313241 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 8307274574495 8107895124720 [71] := branch (takeCase (fun _ => quick 109354689003341 (by decide)) (takeCase (fun _ => quick 5649499950767323 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 357212806703285 348643773456000 [71] := branch (takeCase (fun _ => quick 256640435812583 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [43, 71] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4443425935195 4334490800640 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 191067315213385 186481615582080 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [43, 71] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 102198796509485 99693289058880 [71] := branch (takeCase (fun _ => quick 749868865177727 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [43, 71] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [43, 71] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 43, 71] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_73 : safe 21419954855 21204716544 1 73 48 :=
  scan_sound 21419954855 21204716544 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(1511703513335,0),(13,0),(3,0),(532769848601,0),(31200462175,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(1956075499601,0),(7,0),(3,0),(23,0),(200816566201,0),(3,0),(11,0),(5,0),(3,0),(362099963879,0),(19,0),(3,0),(5,0),(3303935489359,0),(3,0),(7,0),(536021643505,0),(3,0),(895979494997,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_169 : safe 21419954855 21204716544 1 169 15 :=
  scan_sound 21419954855 21204716544 1 169 [(13,0),(3,0),(2643894980255,0),(5,0),(3,0),(15682225217,0),(13,0),(3,0),(5,0),(11,0),(3,0),(1380236292173,0),(3984331277107,0),(3,0),(3922160188631,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 21419954855 21204716544 1 := block (n:=63) (join z_2_2_1_1_11_73 z_2_2_1_1_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_73 : safe 21419954855 21204716544 2 73 48 :=
  scan_sound 21419954855 21204716544 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(21463853067307,0),(74674024061731,0),(3,0),(13,0),(149870359308667,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(274633007265691,0),(7,0),(3,0),(189938585433475,0),(13,0),(3,0),(11,0),(5,0),(3,0),(110720794089355,0),(131985106874947,0),(3,0),(5,0),(431829840020443,0),(3,0),(7,0),(19,0),(3,0),(563116547945635,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_169 : safe 21419954855 21204716544 2 169 15 :=
  scan_sound 21419954855 21204716544 2 169 [(13,0),(3,0),(484624932831739,0),(5,0),(3,0),(648257058651451,0),(467194940497867,0),(3,0),(5,0),(11,0),(3,0),(169,0),(312169013914867,0),(3,0),(19,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 21419954855 21204716544 2 := block (n:=63) (join z_2_2_1_1_12_73 z_2_2_1_1_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_73 : safe 21419954855 21204716544 3 73 48 :=
  scan_sound 21419954855 21204716544 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(20105254346954063,0),(65,0),(3,0),(4981484229763937,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(21664494771715337,0),(7,0),(3,0),(115,0),(34043219752513,0),(3,0),(11,0),(5,0),(3,0),(4606646470357919,0),(247,0),(3,0),(5,0),(3918640909770967,0),(3,0),(7,0),(3479136602489833,0),(3,0),(18522860582492069,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_169 : safe 21419954855 21204716544 3 169 15 :=
  scan_sound 21419954855 21204716544 3 169 [(13,0),(3,0),(4387212044008007,0),(5,0),(3,0),(20705927161162073,0),(13,0),(3,0),(5,0),(11,0),(3,0),(33495491121959885,0),(28424464338159283,0),(3,0),(7387705538254319,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 21419954855 21204716544 3 := block (n:=63) (join z_2_2_1_1_13_73 z_2_2_1_1_13_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_73 : safe 21419954855 21204716544 4 73 19 :=
  scan_sound 21419954855 21204716544 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(76316902494215587,0),(815108637438042067,0),(3,0),(1302426599932977763,0),(2503616243332893763,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 21419954855 21204716544 4 := block (n:=19) z_2_2_1_1_14_73 (by decide)
private lemma b_2_2_1_1_15 : barrier 21419954855 21204716544 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 21419954855 21204716544 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 21419954855 21204716544 [] := by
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

private lemma row_2_2_1_1 : certified 301689505 294509952 [71] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 713529124853 (by decide)) (takeCase (fun _ => quick 3974356913251 (by decide)) (takeCase (fun _ => quick 1187593502668421 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 12972648715 12670621344 [71] := branch (takeCase (fun _ => quick 333826331353 (by decide)) (takeCase (fun _ => quick 57815928566687 (by decide)) (takeCase (fun _ => quick 2935033612508329 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 557823894745 544843411200 [71] := branch (takeCase (fun _ => quick 4210029398539 (by decide)) (takeCase (fun _ => quick 442149844346909 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 23986427474035 23428273375008 [71] := branch (takeCase (fun _ => quick 367854018914209 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [43, 71] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6938858615 6786000144 [71] := branch (takeCase (fun _ => quick 441886430213 (by decide)) (takeCase (fun _ => quick 26080234587523 (by decide)) (takeCase (fun _ => quick 1904678486446229 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 298370920445 291952233468 [71] := branch (takeCase (fun _ => quick 19499726229071 (by decide)) (takeCase (fun _ => quick 461641412976601 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 12829949579135 12554100266400 [71] := branch (takeCase (fun _ => quick 40804674388013 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 551687831902805 539826465682476 [71] := branch (takeCase (fun _ => quick 26666163927358631 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [43, 71] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 159593748145 156090274560 [71] := branch (takeCase (fun _ => quick 289265274691 (by decide)) (takeCase (fun _ => quick 66596582195237 (by decide)) (takeCase (fun _ => quick 4678766087373619 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6862531170235 6715429312320 [71] := branch (takeCase (fun _ => quick 24973779016009 (by decide)) (takeCase (fun _ => quick 2101637950244783 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 295088840320105 288767007936000 [71] := branch (takeCase (fun _ => quick 1173547520786011 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [43, 71] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3670656207335 3590088586128 [71] := branch (takeCase (fun _ => quick 164544966280373 (by decide)) (takeCase (fun _ => quick 6685444414011523 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 157838216915405 154455402125916 [71] := branch (takeCase (fun _ => quick 10949877695559071 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [43, 71] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 84425092768705 82572049752192 [71] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [43, 71] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [43, 71] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 43, 71] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5732100595 5596462080 [71] := branch (takeCase (fun _ => quick 66275245345 (by decide)) (takeCase (fun _ => quick 5564336996183 (by decide)) (takeCase (fun _ => quick 330743693413489 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 246480325585 240775061760 [71] := branch (takeCase (fun _ => quick 2211010315747 (by decide)) (takeCase (fun _ => quick 175462563947141 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 10598654000155 10353454848000 [71] := branch (takeCase (fun _ => quick 61409505148201 (by decide)) (takeCase (fun _ => quick 5764472830850831 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 455742122006665 445198685656320 [71] := branch (takeCase (fun _ => quick 820485351479803 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [43, 71] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 131838313685 128951813760 [71] := branch (takeCase (fun _ => quick 1823872963463 (by decide)) (takeCase (fun _ => quick 106479224678209 (by decide)) (takeCase (fun _ => quick 7098655552775351 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5669047488455 5547858714720 [71] := branch (takeCase (fun _ => quick 53265545608469 (by decide)) (takeCase (fun _ => quick 1596439407473923 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 243769042003565 238560855456000 [71] := branch (takeCase (fun _ => quick 1305584748573887 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [43, 71] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 3032281214755 2966124902400 [71] := branch (takeCase (fun _ => quick 30677590260241 (by decide)) (takeCase (fun _ => quick 2285584835233511 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 130388092234465 127610782732800 [71] := branch (takeCase (fun _ => quick 1834741828748467 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [43, 71] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 69742467939365 68221105941120 [71] := branch (takeCase (fun _ => quick 704598859413527 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [43, 71] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [43, 71] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 43, 71] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 108909911305 106333552512 [71] := branch (takeCase (fun _ => quick 6632005230715 (by decide)) (takeCase (fun _ => quick 129507332554157 (by decide)) (takeCase (fun _ => quick 25178055344876011 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4683126186115 4574759429664 [71] := branch (takeCase (fun _ => quick 57448908917233 (by decide)) (takeCase (fun _ => quick 18677618893938215 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 201374426002945 196717072147200 [71] := branch (takeCase (fun _ => quick 517991644226899 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [43, 71] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2504927960015 2450102272464 [71] := branch (takeCase (fun _ => quick 30648888894653 (by decide)) (takeCase (fun _ => quick 9194078112844171 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 107711902280645 105410081858508 [71] := branch (takeCase (fun _ => quick 4511221550458295 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [43, 71] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 57613343080345 56356782831360 [71] := branch (takeCase (fun _ => quick 799957641325003 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [43, 71] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [43, 71] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 43, 71] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2069288314795 2020338270720 [71] := branch (takeCase (fun _ => quick 17043374800633 (by decide)) (takeCase (fun _ => quick 763586448241343 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 88979397536185 86920462419840 [71] := branch (takeCase (fun _ => quick 45619472722795 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [43, 71] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 47593631240285 46551960987840 [71] := branch (takeCase (fun _ => quick 527311442280815 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [43, 71] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [43, 71] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 43, 71] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 39316477981105 38386427916672 [71] := branch (takeCase (fun _ => quick 1191209166051907 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [43, 71] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [43, 71] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 43, 71] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 747013081640995 729342131189760 [71] := branch (takeCase (fun _ => quick 1048260387372817 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [43, 71] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [43, 71] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 43, 71] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [43, 71] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 43, 71] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [43, 71] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 43, 71] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 43, 71] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_73 : safe 14655758585 14476492800 1 73 46 :=
  scan_sound 14655758585 14476492800 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(153282242111,0),(5,0),(3,0),(11977012277,0),(7,0),(3,0),(5,0),(280759406989,0),(3,0),(71785265513,0),(65,0),(3,0),(95197612679,0),(84950908417,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(70630859539,0),(3,0),(258370415183,0),(7,0),(3,0),(115,0),(233252068327,0),(3,0),(11,0),(5,0),(3,0),(43879653497,0),(95,0),(3,0),(5,0),(449641106449,0),(3,0),(7,0),(293831368111,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 14655758585 14476492800 1 := block (n:=46) z_3_1_1_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_73 : safe 14655758585 14476492800 2 73 46 :=
  scan_sound 14655758585 14476492800 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(12471063820093,0),(7,0),(3,0),(5,0),(6910091792557,0),(3,0),(9301011712693,0),(20784419696317,0),(3,0),(65,0),(22744491736933,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(21457249014637,0),(3,0),(49781216161093,0),(7,0),(3,0),(1107119064157,0),(65,0),(3,0),(11,0),(5,0),(3,0),(14008603915093,0),(5140082562973,0),(3,0),(5,0),(59520243997957,0),(3,0),(7,0),(95,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 14655758585 14476492800 2 := block (n:=46) z_3_1_1_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_73 : safe 14655758585 14476492800 3 73 46 :=
  scan_sound 14655758585 14476492800 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(769932346012037,0),(7,0),(3,0),(5,0),(1584419532301261,0),(3,0),(1418544633885713,0),(65,0),(3,0),(383943560139071,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2479660625475091,0),(3,0),(5513125095350423,0),(7,0),(3,0),(115,0),(2351175389768287,0),(3,0),(11,0),(5,0),(3,0),(5116302379612097,0),(1235,0),(3,0),(5,0),(10710018110922121,0),(3,0),(7,0),(10240450946319799,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 14655758585 14476492800 3 := block (n:=46) z_3_1_1_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_73 : safe 14655758585 14476492800 4 73 23 :=
  scan_sound 14655758585 14476492800 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(66946914060604573,0),(5,0),(3,0),(154003537704940813,0),(7,0),(3,0),(5,0),(79122968781769453,0),(3,0),(278927534443195453,0),(242309906293232653,0),(3,0),(265948950092273533,0),(61866575809126813,0),(3,0),(306920655960132013,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 14655758585 14476492800 4 := block (n:=23) z_3_1_1_1_14_73 (by decide)
private lemma b_3_1_1_1_15 : barrier 14655758585 14476492800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 14655758585 14476492800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 14655758585 14476492800 [] := by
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

private lemma row_3_1_1_1 : certified 206419135 201062400 [71] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 65623392683 (by decide)) (takeCase (fun _ => quick 11628569024893 (by decide)) (takeCase (fun _ => quick 873905151581723 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 8876022805 8650252800 [71] := branch (takeCase (fun _ => quick 71051665351 (by decide)) (takeCase (fun _ => quick 7682425214081 (by decide)) (takeCase (fun _ => quick 99887772709111 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 381668980615 371965440000 [71] := branch (takeCase (fun _ => quick 873613149397 (by decide)) (takeCase (fun _ => quick 49879772539907 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 16411766166445 15994518489600 [71] := branch (takeCase (fun _ => quick 221179542613759 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 705705945157135 687764299622400 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [43, 71] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4747640105 4632812800 [71] := branch (takeCase (fun _ => quick 11701904411 (by decide)) (takeCase (fun _ => quick 2810572611981 (by decide)) (takeCase (fun _ => quick 324519836515211 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 204148524515 199316241600 [71] := branch (takeCase (fun _ => quick 768523746257 (by decide)) (takeCase (fun _ => quick 70266711444007 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 8778386554145 8570703680000 [71] := branch (takeCase (fun _ => quick 93220177623539 (by decide)) (takeCase (fun _ => quick 6714491653105909 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 377470621828235 368540363531200 [71] := branch (takeCase (fun _ => quick 2942454861767513 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [43, 71] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 109195722415 106563072000 [71] := branch (takeCase (fun _ => quick 1266860966557 (by decide)) (takeCase (fun _ => quick 72585794255867 (by decide)) (takeCase (fun _ => quick 868098135471277 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4695416063845 4584633984000 [71] := branch (takeCase (fun _ => quick 21936756800599 (by decide)) (takeCase (fun _ => quick 4657393083814769 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 201902890745335 197141683200000 [71] := branch (takeCase (fun _ => quick 777252759605893 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [43, 71] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2511501615545 2450959033600 [71] := branch (takeCase (fun _ => quick 4499941162859 (by decide)) (takeCase (fun _ => quick 1225018183896509 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 107994569468435 105446942059200 [71] := branch (takeCase (fun _ => quick 52728242948033 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [43, 71] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 57764537157535 56372066150400 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [43, 71] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [43, 71] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 43, 71] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3921963565 3830238720 [71] := branch (takeCase (fun _ => quick 27576536959 (by decide)) (takeCase (fun _ => quick 740390522633 (by decide)) (takeCase (fun _ => quick 65919298572847 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 168644433295 164787315840 [71] := branch (takeCase (fun _ => quick 617379389437 (by decide)) (takeCase (fun _ => quick 1451861019419 (by decide)) (takeCase (fun _ => quick 10716813136963597 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 7251710631685 7085941632000 [71] := branch (takeCase (fun _ => quick 83787538003063 (by decide)) (takeCase (fun _ => quick 6854323605059153 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 311823557162455 304695577226880 [71] := branch (takeCase (fun _ => quick 665025527026405 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [43, 71] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 90205161995 88255083840 [71] := branch (takeCase (fun _ => quick 522377897177 (by decide)) (takeCase (fun _ => quick 69839254675039 (by decide)) (takeCase (fun _ => quick 779211014234537 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3878821965785 3796974402480 [71] := branch (takeCase (fun _ => quick 18447198626699 (by decide)) (takeCase (fun _ => quick 3396241638169453 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 166789344528755 163271905104000 [71] := branch (takeCase (fun _ => quick 1634025680632481 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [43, 71] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 2074718725885 2030026521600 [71] := branch (takeCase (fun _ => quick 17761979771023 (by decide)) (takeCase (fun _ => quick 169571535784313 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 89212905213055 87337277395200 [71] := branch (takeCase (fun _ => quick 981706430784301 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [43, 71] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 47718530695355 46690769590080 [71] := branch (takeCase (fun _ => quick 648714160075337 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [43, 71] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [43, 71] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 43, 71] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 74517307735 72784588800 [71] := branch (takeCase (fun _ => quick 949402622053 (by decide)) (takeCase (fun _ => quick 45511530894323 (by decide)) (takeCase (fun _ => quick 174036655997173 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 3204244232605 3131391513600 [71] := branch (takeCase (fun _ => quick 5346771906991 (by decide)) (takeCase (fun _ => quick 859161542376281 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 137782502002015 134651489280000 [71] := branch (takeCase (fun _ => quick 1188166782209677 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [43, 71] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1713898077905 1677078233600 [71] := branch (takeCase (fun _ => quick 16886796770531 (by decide)) (takeCase (fun _ => quick 1608820421416581 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 73697617349915 72152479459200 [71] := branch (takeCase (fun _ => quick 258204670081577 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [43, 71] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 39419655791815 38575832064000 [71] := branch (takeCase (fun _ => quick 55539105193237 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [43, 71] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [43, 71] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 43, 71] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1415828846965 1382917240320 [71] := branch (takeCase (fun _ => quick 2618052666535 (by decide)) (takeCase (fun _ => quick 1314665271420065 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 60880640419495 59496871271040 [71] := branch (takeCase (fun _ => quick 291434822936437 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [43, 71] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 32564063480195 31864718079040 [71] := branch (takeCase (fun _ => quick 150587249490929 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [43, 71] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 748973460044485 732946137369600 [71] := branch (takeCase (fun _ => quick 1396018337219383 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [43, 71] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [43, 71] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 43, 71] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 26900748092335 26275437619200 [71] := branch (takeCase (fun _ => quick 327838456824733 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [43, 71] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 618717206123705 605429875142400 [71] := branch (takeCase (fun _ => quick 2201512666197611 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [43, 71] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [43, 71] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 43, 71] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 511114213754365 499233324817920 [71] := branch (takeCase (fun _ => quick 4228652502647695 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [43, 71] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [43, 71] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 43, 71] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [43, 71] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 43, 71] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [43, 71] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 43, 71] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 43, 71] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 2683448755 2613895680 [71] := branch (takeCase (fun _ => quick 16479156193 (by decide)) (takeCase (fun _ => quick 825553094807 (by decide)) (takeCase (fun _ => quick 102274361340721 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 115388296465 112456920960 [71] := branch (takeCase (fun _ => quick 1569987250723 (by decide)) (takeCase (fun _ => quick 67061009271365 (by decide)) (takeCase (fun _ => quick 7763754542469139 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4961696747995 4835707008000 [71] := branch (takeCase (fun _ => quick 2082306350569 (by decide)) (takeCase (fun _ => quick 1954785561410639 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 213352960163785 207935460750720 [71] := branch (takeCase (fun _ => quick 2631879992529979 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [43, 71] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 61719321365 60228512960 [71] := branch (takeCase (fun _ => quick 657645293255 (by decide)) (takeCase (fun _ => quick 9599508108609 (by decide)) (takeCase (fun _ => quick 2919241060754423 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2653930818695 2591194887120 [71] := branch (takeCase (fun _ => quick 30868744136789 (by decide)) (takeCase (fun _ => quick 115622507702323 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 114119025203885 111422748976000 [71] := branch (takeCase (fun _ => quick 1577708409199103 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [43, 71] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1419544391395 1385364710400 [71] := branch (takeCase (fun _ => quick 11560237291729 (by decide)) (takeCase (fun _ => quick 1371568517772839 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 61040408829985 59602168108800 [71] := branch (takeCase (fun _ => quick 147188966932723 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [43, 71] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 32649521002085 31863497251520 [71] := branch (takeCase (fun _ => quick 76587167121239 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [43, 71] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 750938983047955 732860545697280 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [43, 71] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [43, 71] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 43, 71] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 50985526345 49794712704 [71] := branch (takeCase (fun _ => quick 920573397691 (by decide)) (takeCase (fun _ => quick 40982091700205 (by decide)) (takeCase (fun _ => quick 3653680046008363 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2192377632835 2142304344288 [71] := branch (takeCase (fun _ => quick 133212685211569 (by decide)) (takeCase (fun _ => quick 10652991008594183 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 94272238211905 92120218502400 [71] := branch (takeCase (fun _ => quick 126367359941011 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [43, 71] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1172667105935 1147353171888 [71] := branch (takeCase (fun _ => quick 13192324046717 (by decide)) (takeCase (fun _ => quick 898417901834779 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 50424685555205 49362262599636 [71] := branch (takeCase (fun _ => quick 2499154681628567 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [43, 71] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 26971343436505 26391197733120 [71] := branch (takeCase (fun _ => quick 296802325182475 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [43, 71] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 620340899039615 606999622641456 [71] := branch (takeCase (fun _ => quick 24273953652164141 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [43, 71] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [43, 71] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 43, 71] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 968725000555 946230236160 [71] := branch (takeCase (fun _ => quick 9379728632761 (by decide)) (takeCase (fun _ => quick 778724997851135 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 41655175023865 40709405387520 [71] := branch (takeCase (fun _ => quick 399497685679531 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [43, 71] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_2_1 : certified 22280675012765 21802721691520 [71] := branch (takeCase (fun _ => quick 67030651003055 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [43, 71] := branch (takeCase row_4_3_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 512455525293595 501502025164800 [71] := branch (takeCase (fun _ => quick 6735474155833129 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [43, 71] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [43, 71] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 43, 71] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 18405775010545 17978505181824 [71] := branch (takeCase (fun _ => quick 659680740443779 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 791448325453435 773484325208928 [71] := branch (takeCase (fun _ => quick 38548561341150217 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [43, 71] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 423332825242535 414254723564528 [71] := branch (takeCase (fun _ => quick 18521528536175477 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [43, 71] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [43, 71] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 43, 71] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 349709725200355 341591729149440 [71] := branch (takeCase (fun _ => quick 276842939604433 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [43, 71] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [43, 71] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 43, 71] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [43, 71] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 43, 71] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [43, 71] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 43, 71] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [43, 71] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 43, 71] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 43, 71] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 34884833815 33980728320 [71] := branch (takeCase (fun _ => quick 208809721381 (by decide)) (takeCase (fun _ => quick 16844555700275 (by decide)) (takeCase (fun _ => quick 1638962369352373 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1500047854045 1461943607040 [71] := branch (takeCase (fun _ => quick 5822155573999 (by decide)) (takeCase (fun _ => quick 108072276014873 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 64502057723935 62864347392000 [71] := branch (takeCase (fun _ => quick 255143020315213 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [43, 71] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 802351177745 782972615040 [71] := branch (takeCase (fun _ => quick 2430870416675 (by decide)) (takeCase (fun _ => quick 415702268374597 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 34501100643035 33685617278880 [71] := branch (takeCase (fun _ => quick 446501888833001 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [43, 71] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_3_1 : certified 18454077088135 18009786009600 [71] := branch (takeCase (fun _ => quick 63692792727253 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 793525314789805 774830111731200 [71] := branch (takeCase (fun _ => quick 10156898760856831 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [43, 71] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 424443773027105 414226494084480 [71] := branch (takeCase (fun _ => quick 2372892253387763 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [43, 71] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [43, 71] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 43, 71] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 662811842485 647332874496 [71] := branch (takeCase (fun _ => quick 10756769355751 (by decide)) (takeCase (fun _ => quick 2479017014349665 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 28500909226855 27850025714112 [71] := branch (takeCase (fun _ => quick 1452339597513013 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [43, 71] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 15244672377155 14915628316512 [71] := branch (takeCase (fun _ => quick 582560664334001 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 655520912217665 641711009162664 [71] := branch (takeCase (fun _ => quick 35223197228616659 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [43, 71] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 350627464674565 343086423482880 [71] := branch (takeCase (fun _ => quick 3381608954260087 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [43, 71] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [43, 71] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 43, 71] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 12593425007215 12301023651840 [71] := branch (takeCase (fun _ => quick 126792032248669 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 541517275310245 529223585748480 [71] := branch (takeCase (fun _ => quick 6845761048702615 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [43, 71] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 289648775165945 283436086644480 [71] := branch (takeCase (fun _ => quick 2066950330256555 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [43, 71] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [43, 71] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 43, 71] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 239275075137085 233721148421376 [71] := branch (takeCase (fun _ => quick 1593558969724111 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [43, 71] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [43, 71] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 43, 71] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [43, 71] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [43, 71] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 43, 71] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [43, 71] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [43, 71] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 43, 71] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [43, 71] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 43, 71] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 43, 71] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 453502839595 441749552640 [71] := branch (takeCase (fun _ => quick 3729941477497 (by decide)) (takeCase (fun _ => quick 377041602609983 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 19500622102585 19005270526080 [71] := branch (takeCase (fun _ => quick 214400464267243 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 838526750411155 817236672384000 [71] := branch (takeCase (fun _ => quick 10589968429857601 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [43, 71] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 10430565310685 10178645942080 [71] := branch (takeCase (fun _ => quick 98345811068399 (by decide)) (takeCase (fun _ => quick 6666362515142553 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 448514308359455 437913108371760 [71] := branch (takeCase (fun _ => quick 2932497629449037 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [43, 71] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 239903002145755 234127262899200 [71] := branch (takeCase (fun _ => quick 1807259418077161 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [43, 71] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [43, 71] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 43, 71] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 8616553952305 8415328977792 [71] := branch (takeCase (fun _ => quick 572787432846019 (by decide)) (takeCase (fun _ => quick 727163216071973 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 370511819949115 362050403521824 [71] := branch (takeCase (fun _ => quick 16334611006592713 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [43, 71] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 198180740903015 193903205196624 [71] := branch (takeCase (fun _ => quick 1029255020734133 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [43, 71] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [43, 71] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [43, 71] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 43, 71] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 163714525093795 159913338055680 [71] := branch (takeCase (fun _ => quick 1430027789331601 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [43, 71] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [43, 71] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [43, 71] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 43, 71] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [43, 71] := branch (capEnd (by decide))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [43, 71] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 43, 71] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [43, 71] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 43, 71] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [43, 71] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 43, 71] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 43, 71] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5895536914735 5742744268800 [71] := branch (takeCase (fun _ => quick 42711671853853 (by decide)) (takeCase (fun _ => quick 4021460812179323 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 253508087333605 247068520473600 [71] := branch (takeCase (fun _ => quick 692060327849431 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [43, 71] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 135597349038905 132322399193600 [71] := branch (takeCase (fun _ => quick 747015550767851 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [43, 71] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [43, 71] := branch (capEnd (by decide))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [43, 71] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 43, 71] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 112015201379965 109399278320640 [71] := branch (takeCase (fun _ => quick 128467456763407 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [43, 71] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [43, 71] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 43, 71] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [43, 71] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 43, 71] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [43, 71] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 43, 71] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [43, 71] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 43, 71] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 43, 71] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 76641979891555 74655675578880 [71] := branch (takeCase (fun _ => quick 726824481016657 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [43, 71] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [43, 71] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 43, 71] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [43, 71] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 43, 71] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [43, 71] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 43, 71] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [43, 71] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 43, 71] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 43, 71] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [43, 71] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 43, 71] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [43, 71] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 43, 71] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [43, 71] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 43, 71] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 43, 71] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [43, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [43, 71] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 43, 71] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [43, 71] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 43, 71] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 43, 71] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [43, 71] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 43, 71] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 43, 71] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [43, 71] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 43, 71] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 43, 71] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 43, 71] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 43, 71] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 43, 71] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 43, 71] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def start : Finset ℕ := {1,3,5,13,15,19,23,39,43}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 161 at hi
  have u : i ≤ 130 := by omega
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
  · exact ⟨{3,15,23},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩
  · exact ⟨{43},by decide,by decide⟩
  · exact ⟨{1,43},by decide,by decide⟩
  · exact ⟨{1,5,39},by decide,by decide⟩
  · exact ⟨{3,43},by decide,by decide⟩
  · exact ⟨{1,3,43},by decide,by decide⟩
  · exact ⟨{5,43},by decide,by decide⟩
  · exact ⟨{1,5,43},by decide,by decide⟩
  · exact ⟨{3,5,19,23},by decide,by decide⟩
  · exact ⟨{3,5,43},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{1,13,39},by decide,by decide⟩
  · exact ⟨{15,39},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{13,43},by decide,by decide⟩
  · exact ⟨{1,13,43},by decide,by decide⟩
  · exact ⟨{15,43},by decide,by decide⟩
  · exact ⟨{1,15,43},by decide,by decide⟩
  · exact ⟨{1,3,13,43},by decide,by decide⟩
  · exact ⟨{3,15,43},by decide,by decide⟩
  · exact ⟨{19,43},by decide,by decide⟩
  · exact ⟨{1,19,43},by decide,by decide⟩
  · exact ⟨{1,5,15,43},by decide,by decide⟩
  · exact ⟨{3,19,43},by decide,by decide⟩
  · exact ⟨{23,43},by decide,by decide⟩
  · exact ⟨{1,23,43},by decide,by decide⟩
  · exact ⟨{1,5,19,43},by decide,by decide⟩
  · exact ⟨{3,23,43},by decide,by decide⟩
  · exact ⟨{1,3,23,43},by decide,by decide⟩
  · exact ⟨{5,23,43},by decide,by decide⟩
  · exact ⟨{1,5,23,43},by decide,by decide⟩
  · exact ⟨{15,19,39},by decide,by decide⟩
  · exact ⟨{1,15,19,39},by decide,by decide⟩
  · exact ⟨{13,19,43},by decide,by decide⟩
  · exact ⟨{1,13,19,43},by decide,by decide⟩
  · exact ⟨{15,19,43},by decide,by decide⟩
  · exact ⟨{1,15,19,43},by decide,by decide⟩
  · exact ⟨{13,23,43},by decide,by decide⟩
  · exact ⟨{1,13,23,43},by decide,by decide⟩
  · exact ⟨{15,23,43},by decide,by decide⟩
  · exact ⟨{39,43},by decide,by decide⟩
  · exact ⟨{1,39,43},by decide,by decide⟩
  · exact ⟨{3,15,23,43},by decide,by decide⟩
  · exact ⟨{3,39,43},by decide,by decide⟩
  · exact ⟨{1,3,39,43},by decide,by decide⟩
  · exact ⟨{5,39,43},by decide,by decide⟩
  · exact ⟨{1,5,39,43},by decide,by decide⟩
  · exact ⟨{1,3,19,23,43},by decide,by decide⟩
  · exact ⟨{3,5,39,43},by decide,by decide⟩
  · exact ⟨{1,3,5,39,43},by decide,by decide⟩
  · exact ⟨{1,5,13,15,19,39},by decide,by decide⟩
  · exact ⟨{3,5,19,23,43},by decide,by decide⟩
  · exact ⟨{13,15,23,43},by decide,by decide⟩
  · exact ⟨{13,39,43},by decide,by decide⟩
  · exact ⟨{1,13,39,43},by decide,by decide⟩
  · exact ⟨{15,39,43},by decide,by decide⟩
  · exact ⟨{1,15,39,43},by decide,by decide⟩
  · exact ⟨{1,3,13,39,43},by decide,by decide⟩
  · exact ⟨{3,15,39,43},by decide,by decide⟩
  · exact ⟨{19,39,43},by decide,by decide⟩
  · exact ⟨{1,19,39,43},by decide,by decide⟩
  · exact ⟨{1,5,15,39,43},by decide,by decide⟩
  · exact ⟨{3,19,39,43},by decide,by decide⟩
  · exact ⟨{23,39,43},by decide,by decide⟩
  · exact ⟨{1,23,39,43},by decide,by decide⟩
  · exact ⟨{1,5,19,39,43},by decide,by decide⟩
  · exact ⟨{3,23,39,43},by decide,by decide⟩
  · exact ⟨{1,3,23,39,43},by decide,by decide⟩
  · exact ⟨{5,23,39,43},by decide,by decide⟩
  · exact ⟨{1,5,23,39,43},by decide,by decide⟩
  · exact ⟨{3,13,15,19,23,39},by decide,by decide⟩
  · exact ⟨{3,5,23,39,43},by decide,by decide⟩
  · exact ⟨{13,19,39,43},by decide,by decide⟩
  · exact ⟨{1,13,19,39,43},by decide,by decide⟩
  · exact ⟨{15,19,39,43},by decide,by decide⟩
  · exact ⟨{1,15,19,39,43},by decide,by decide⟩
  · exact ⟨{13,23,39,43},by decide,by decide⟩
  · exact ⟨{1,13,23,39,43},by decide,by decide⟩
  · exact ⟨{15,23,39,43},by decide,by decide⟩
  · exact ⟨{1,15,23,39,43},by decide,by decide⟩
  · exact ⟨{1,3,13,23,39,43},by decide,by decide⟩
  · exact ⟨{3,15,23,39,43},by decide,by decide⟩
  · exact ⟨{19,23,39,43},by decide,by decide⟩
  · exact ⟨{1,19,23,39,43},by decide,by decide⟩
  · exact ⟨{1,5,15,23,39,43},by decide,by decide⟩
  · exact ⟨{3,19,23,39,43},by decide,by decide⟩
  · exact ⟨{1,3,19,23,39,43},by decide,by decide⟩
  · exact ⟨{5,19,23,39,43},by decide,by decide⟩
  · exact ⟨{1,5,19,23,39,43},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43, 57, 65, 69, 71, 95, 115, 129, 195, 213, 215, 247, 285, 299, 345, 355, 437, 559, 645, 741, 817, 897, 923, 989, 1065, 1235, 1311, 1349, 1495, 1633, 1677, 2185, 2451, 2769, 2795, 2967, 3053, 3705, 4047, 4085, 4485, 4615, 4899, 4945, 5681, 6555, 6745, 8165, 8385, 9159, 10621, 12255, 12857, 13845, 14835, 15265, 17043, 17537, 18791, 20235, 21229, 24495, 28405, 31027, 31863, 38571, 39689, 45795, 52611, 53105, 56373, 58007, 63687, 64285, 70219, 85215, 87685, 93081, 93955, 106145, 119067, 155135, 159315, 174021, 192855, 198445, 210657, 244283, 263055, 281865, 290035, 318435, 351095, 403351, 465405, 595335, 732849, 754091, 870105, 912847, 1053285, 1210053, 1221415, 1334161, 2016755, 2262273, 2738541, 3664245, 3770455, 4002483, 4564235, 6050265, 6670805, 11311365, 13692705, 17344093, 20012415, 52032279, 86720465]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 260161395 39 31 250773645 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*43^g*71^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*43^g*71^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 71 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 260161395 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 71))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 73^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 73^8 ≤ m := by
      rw [show 73^8=73^7*73 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 260161395*73^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 73 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 73) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=71) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*43^g*71^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (71^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 43),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 260161395 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*71^(h-1)*m
  have en : 3*N*m = 260161395*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 71) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (52032279*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 260161395*M = 52032279*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (52032279*M) := (show Odd 52032279 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 43 by decide).pow).mul (show Odd 71 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (71, 1, false)] 73 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*43^e5*71^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := caseK
