import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private lemma z_1_1_1_1_11_61 : safe 72063485 70963200 1 61 35 :=
  scan_sound 72063485 70963200 1 61 [(0,0),(3,0),(5,0),(542071459,72),(3,0),(445966223,64),(610669921,60),(3,0),(7,0),(990069127,52),(3,0),(1050424211,47),(5,0),(3,0),(154841297,40),(7,0),(3,0),(5,0),(425631049,34),(3,0),(541145333,32),(65,0),(3,0),(166993979,28),(1001425837,27),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(456733399,20),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 72063485 70963200 1 := block (n:=35) z_1_1_1_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_61 : safe 72063485 70963200 2 61 35 :=
  scan_sound 72063485 70963200 2 61 [(0,0),(3,0),(5,0),(61915538977,0),(3,0),(68667075193,0),(48607075417,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(41506759993,0),(7,0),(3,0),(5,0),(99314972137,0),(3,0),(60886865233,0),(17478682297,0),(3,0),(65,0),(102579396673,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(124681245097,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 72063485 70963200 2 := block (n:=35) z_1_1_1_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_61 : safe 72063485 70963200 3 61 35 :=
  scan_sound 72063485 70963200 3 61 [(0,0),(3,0),(5,0),(1883354962891,0),(3,0),(4127315705663,0),(65,0),(3,0),(7,0),(5286851478247,0),(3,0),(65,0),(5,0),(3,0),(8783639359457,0),(7,0),(3,0),(5,0),(1909308445321,0),(3,0),(3974537684093,0),(65,0),(3,0),(6955207606931,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(18742083144151,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 72063485 70963200 3 := block (n:=35) z_1_1_1_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_61 : safe 72063485 70963200 4 61 35 :=
  scan_sound 72063485 70963200 4 61 [(0,0),(3,0),(5,0),(133148765512153,0),(3,0),(300086268222793,0),(198298123849993,0),(3,0),(7,0),(85442490287593,0),(3,0),(630718141517593,0),(5,0),(3,0),(352343463496393,0),(7,0),(3,0),(5,0),(1008609917088553,0),(3,0),(284512589579833,0),(383097873018313,0),(3,0),(1162400795062393,0),(1675597367113753,0),(3,0),(1178149948889833,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1952367269190313,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 72063485 70963200 4 := block (n:=35) z_1_1_1_1_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_61 : safe 72063485 70963200 5 61 35 :=
  scan_sound 72063485 70963200 5 61 [(0,0),(3,0),(5,0),(5094962442195379,0),(3,0),(9500360428940783,0),(18358640189434561,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(59293600690552817,0),(7,0),(3,0),(5,0),(95323410811910089,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(144364670916932317,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 72063485 70963200 5 := block (n:=35) z_1_1_1_1_15_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_61 : safe 72063485 70963200 6 61 2 :=
  scan_sound 72063485 70963200 6 61 [(0,0),(3,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 72063485 70963200 6 := block (n:=2) z_1_1_1_1_16_61 (by decide)
private lemma row_1_1_1_1_1 : certified 72063485 70963200 [] := by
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
private lemma z_1_1_1_1_21_61 : safe 4251745615 4188011520 1 61 36 :=
  scan_sound 4251745615 4188011520 1 61 [(0,0),(3,0),(5,0),(14241951929,0),(3,0),(4096193725,0),(39415694099,0),(3,0),(7,0),(17761590053,0),(3,0),(26755005577,0),(5,0),(3,0),(38164708963,0),(7,0),(3,0),(5,0),(74151265355,0),(3,0),(47512924303,0),(65,0),(3,0),(28362756097,0),(39845410103,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(28249074197,0),(3,0),(78026279929,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 4251745615 4188011520 1 := block (n:=36) z_1_1_1_1_21_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_61 : safe 4251745615 4188011520 2 61 36 :=
  scan_sound 4251745615 4188011520 2 61 [(0,0),(3,0),(5,0),(757355043155,0),(3,0),(3540873967835,0),(1600635717755,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(964367899931,0),(7,0),(3,0),(5,0),(5733210993707,0),(3,0),(2624811132899,0),(7663359215003,0),(3,0),(65,0),(1445513852339,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2553827832683,0),(3,0),(13663756220627,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 4251745615 4188011520 2 := block (n:=36) z_1_1_1_1_22_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_61 : safe 4251745615 4188011520 3 61 36 :=
  scan_sound 4251745615 4188011520 3 61 [(0,0),(3,0),(5,0),(1674656967089,0),(3,0),(145841324077261,0),(65,0),(3,0),(7,0),(304264197450053,0),(3,0),(65,0),(5,0),(3,0),(98406745156243,0),(7,0),(3,0),(5,0),(416687188758539,0),(3,0),(112110884985511,0),(65,0),(3,0),(182039466736009,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(179271025065749,0),(3,0),(248194164690289,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 4251745615 4188011520 3 := block (n:=36) z_1_1_1_1_23_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_61 : safe 4251745615 4188011520 4 61 36 :=
  scan_sound 4251745615 4188011520 4 61 [(0,0),(3,0),(5,0),(4145295144487163,0),(3,0),(10822141373422667,0),(9828937389479819,0),(3,0),(7,0),(8702070521344043,0),(3,0),(27280069299408059,0),(5,0),(3,0),(16324333585232075,0),(7,0),(3,0),(5,0),(9094035994370027,0),(3,0),(87887657369062427,0),(3233514239514059,0),(3,0),(18701785058823899,0),(26895867912442811,0),(3,0),(20836693161340715,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(96132495654035051,0),(3,0),(142327793022042107,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 4251745615 4188011520 4 := block (n:=36) z_1_1_1_1_24_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_61 : safe 4251745615 4188011520 5 61 3 :=
  scan_sound 4251745615 4188011520 5 61 [(0,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 4251745615 4188011520 5 := block (n:=3) z_1_1_1_1_25_61 (by decide)
private lemma b_1_1_1_1_26 : barrier 4251745615 4188011520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 4251745615 4188011520 [] := by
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

private lemma row_1_1_1_1 : certified 1221415 1182720 [59] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 13931974033 (by decide)) (takeCase (fun _ => quick 500172332195 (by decide)) (takeCase (fun _ => quick 25735869782713 (by decide)) (takeCase (fun _ => quick 215 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_61 : safe 3098729855 3053030400 1 61 38 :=
  scan_sound 3098729855 3053030400 1 61 [(0,0),(3,0),(5,0),(34734254953,0),(3,0),(17606844461,0),(36647130787,0),(3,0),(7,0),(43030624789,0),(3,0),(33688440377,0),(5,0),(3,0),(7253774579,0),(7,0),(3,0),(5,0),(20365834843,0),(3,0),(55107423071,0),(65,0),(3,0),(62015248433,0),(25921556359,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10920171013,0),(3,0),(72635495081,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 3098729855 3053030400 1 := block (n:=38) z_1_1_1_2_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_61 : safe 3098729855 3053030400 2 61 38 :=
  scan_sound 3098729855 3053030400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(2744260106731,0),(2662535412619,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(3358819726891,0),(7,0),(3,0),(5,0),(197857479739,0),(3,0),(5617003117171,0),(529834290859,0),(3,0),(65,0),(6620580182851,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1725202015099,0),(3,0),(2868892844131,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 3098729855 3053030400 2 := block (n:=38) z_1_1_1_2_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_61 : safe 3098729855 3053030400 3 61 38 :=
  scan_sound 3098729855 3053030400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(91379920265021,0),(65,0),(3,0),(7,0),(6595859672629,0),(3,0),(65,0),(5,0),(3,0),(43183569944099,0),(7,0),(3,0),(5,0),(128553340664347,0),(3,0),(367215570813431,0),(65,0),(3,0),(270359645039417,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1027238130244357,0),(3,0),(596498797632161,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 3098729855 3053030400 3 := block (n:=38) z_1_1_1_2_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_61 : safe 3098729855 3053030400 4 61 38 :=
  scan_sound 3098729855 3053030400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(13120688306204251,0),(16516459040389531,0),(3,0),(7,0),(20183538373348411,0),(3,0),(2580325231970251,0),(5,0),(3,0),(21560644269640411,0),(7,0),(3,0),(5,0),(42584327385639931,0),(3,0),(25210321719852331,0),(46457557222350811,0),(3,0),(2270209441180651,0),(77475005531176651,0),(3,0),(65687469611870011,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(35601696578487931,0),(3,0),(117251818990457611,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 3098729855 3053030400 4 := block (n:=38) z_1_1_1_2_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_61 : safe 3098729855 3053030400 5 61 4 :=
  scan_sound 3098729855 3053030400 5 61 [(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 3098729855 3053030400 5 := block (n:=4) z_1_1_1_2_15_61 (by decide)
private lemma b_1_1_1_2_16 : barrier 3098729855 3053030400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 3098729855 3053030400 [] := by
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

private lemma row_1_1_1_2 : certified 52520845 50883840 [59] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 32827877825 (by decide)) (takeCase (fun _ => quick 1444046944051 (by decide)) (takeCase (fun _ => quick 98025338366057 (by decide)) (takeCase (fun _ => quick 4037862925811371 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 2258396335 2188032000 [59] := branch (takeCase (fun _ => quick 22534450417 (by decide)) (takeCase (fun _ => quick 476230688963 (by decide)) (takeCase (fun _ => quick 70506136396057 (by decide)) (takeCase (fun _ => quick 1889317433729723 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 97111042405 94085402880 [59] := branch (takeCase (fun _ => quick 212812472659 (by decide)) (takeCase (fun _ => quick 60477876759497 (by decide)) (takeCase (fun _ => quick 2062915901947339 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 4175774823415 4045672350720 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 179558317406845 173963911107840 [59] := branch (takeCase (fun _ => quick 1401404914584811 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [43, 59] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_61 : safe 1657460155 1635110400 1 61 44 :=
  scan_sound 1657460155 1635110400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(4520671717,0),(5,0),(3,0),(19141342039,0),(7,0),(3,0),(5,0),(25674170783,0),(3,0),(26988618451,0),(65,0),(3,0),(28189215613,0),(25709849819,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5838428993,0),(3,0),(10023779221,0),(7,0),(3,0),(115,0),(23713503389,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1657460155 1635110400 1 := block (n:=44) z_1_1_2_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_61 : safe 1657460155 1635110400 2 61 44 :=
  scan_sound 1657460155 1635110400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(2362876111151,0),(7,0),(3,0),(5,0),(1978883120639,0),(3,0),(376161286871,0),(799826477999,0),(3,0),(65,0),(559407624551,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3477652845119,0),(3,0),(4635447245831,0),(7,0),(3,0),(4825199959439,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1657460155 1635110400 2 := block (n:=44) z_1_1_2_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_61 : safe 1657460155 1635110400 3 61 44 :=
  scan_sound 1657460155 1635110400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(182873431042759,0),(7,0),(3,0),(5,0),(770616479327,0),(3,0),(36105155285131,0),(65,0),(3,0),(366480796512997,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(369274994383937,0),(3,0),(667297722647341,0),(7,0),(3,0),(115,0),(14140114039109,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1657460155 1635110400 3 := block (n:=44) z_1_1_2_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_61 : safe 1657460155 1635110400 4 61 44 :=
  scan_sound 1657460155 1635110400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(9470966617080911,0),(5,0),(3,0),(7224990692707871,0),(7,0),(3,0),(5,0),(21600944072571071,0),(3,0),(12045640438708271,0),(26526862428663071,0),(3,0),(24704993425589231,0),(44966158792030031,0),(3,0),(53141041662995711,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(78120556436519231,0),(3,0),(31685398186833551,0),(7,0),(3,0),(55045042702847711,0),(31486813561621871,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1657460155 1635110400 4 := block (n:=44) z_1_1_2_1_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_61 : safe 1657460155 1635110400 5 61 8 :=
  scan_sound 1657460155 1635110400 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1657460155 1635110400 5 := block (n:=8) z_1_1_2_1_15_61 (by decide)
private lemma b_1_1_2_1_16 : barrier 1657460155 1635110400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1657460155 1635110400 [] := by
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
private lemma z_1_1_2_1_21_61 : safe 97790149145 96498765440 1 61 45 :=
  scan_sound 97790149145 96498765440 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(1134930814559,0),(5,0),(3,0),(387047438741,0),(7,0),(3,0),(5,0),(876418300397,0),(3,0),(1555226269001,0),(65,0),(3,0),(1010234390951,0),(1865321665761,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2084502959795,0),(3,0),(1963691386991,0),(7,0),(3,0),(115,0),(2477706882311,0),(3,0),(11,0),(5,0),(3,0),(1680613819481,0)] (by decide)
private lemma b_1_1_2_1_21 : barrier 97790149145 96498765440 1 := block (n:=45) z_1_1_2_1_21_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_61 : safe 97790149145 96498765440 2 61 45 :=
  scan_sound 97790149145 96498765440 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(47765816461469,0),(7,0),(3,0),(5,0),(116348742720781,0),(3,0),(170896940814357,0),(33820256513821,0),(3,0),(65,0),(221606254281925,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(212776435551565,0),(3,0),(36175950284965,0),(7,0),(3,0),(270700099129917,0),(65,0),(3,0),(11,0),(5,0),(3,0),(131906957647669,0)] (by decide)
private lemma b_1_1_2_1_22 : barrier 97790149145 96498765440 2 := block (n:=45) z_1_1_2_1_22_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_61 : safe 97790149145 96498765440 3 61 45 :=
  scan_sound 97790149145 96498765440 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(13398943562524901,0),(7,0),(3,0),(5,0),(13548062262450733,0),(3,0),(3701331656076785,0),(65,0),(3,0),(22393500953042783,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(22201083727669683,0),(3,0),(32391885037771703,0),(7,0),(3,0),(115,0),(45489744747203711,0),(3,0),(11,0),(5,0),(3,0),(53515198547224481,0)] (by decide)
private lemma b_1_1_2_1_23 : barrier 97790149145 96498765440 3 := block (n:=45) z_1_1_2_1_23_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_24_61 : safe 97790149145 96498765440 4 61 10 :=
  scan_sound 97790149145 96498765440 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0)] (by decide)
private lemma b_1_1_2_1_24 : barrier 97790149145 96498765440 4 := block (n:=10) z_1_1_2_1_24_61 (by decide)
private lemma b_1_1_2_1_25 : barrier 97790149145 96498765440 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_26 : barrier 97790149145 96498765440 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_2 : certified 97790149145 96498765440 [] := by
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

private lemma row_1_1_2_1 : certified 28092545 27251840 [59] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase (fun _ => quick 226571284631 (by decide)) (takeCase (fun _ => quick 3264943357013 (by decide)) (takeCase (fun _ => quick 3008782487631791 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_61 : safe 71270786665 70346908800 1 61 47 :=
  scan_sound 71270786665 70346908800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(202354115119,0),(5,0),(3,0),(418248695173,0),(7,0),(3,0),(5,0),(969156274781,0),(3,0),(58472178937,0),(65,0),(3,0),(541967676151,0),(1090151817233,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1609643044931,0),(3,0),(146252272447,0),(7,0),(3,0),(115,0),(670649448023,0),(3,0),(11,0),(5,0),(3,0),(283819538953,0),(95,0),(3,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 71270786665 70346908800 1 := block (n:=47) z_1_1_2_2_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_61 : safe 71270786665 70346908800 2 61 47 :=
  scan_sound 71270786665 70346908800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(68707703718797,0),(7,0),(3,0),(5,0),(1501925949053,0),(3,0),(68568477094277,0),(34543262740493,0),(3,0),(65,0),(143593076252597,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(221068252569533,0),(3,0),(99805981239317,0),(7,0),(3,0),(212667767122733,0),(65,0),(3,0),(11,0),(5,0),(3,0),(309793261168037,0),(113738082160877,0),(3,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 71270786665 70346908800 2 := block (n:=47) z_1_1_2_2_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_61 : safe 71270786665 70346908800 3 61 47 :=
  scan_sound 71270786665 70346908800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(7429641267616213,0),(7,0),(3,0),(5,0),(7757239899192989,0),(3,0),(6203049807134497,0),(65,0),(3,0),(11528023705087279,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5505332877390659,0),(3,0),(14758125558397447,0),(7,0),(3,0),(115,0),(20420015969296463,0),(3,0),(11,0),(5,0),(3,0),(12284876613350353,0),(1235,0),(3,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 71270786665 70346908800 3 := block (n:=47) z_1_1_2_2_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_61 : safe 71270786665 70346908800 4 61 13 :=
  scan_sound 71270786665 70346908800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(100063258950199277,0),(5,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 71270786665 70346908800 4 := block (n:=13) z_1_1_2_2_14_61 (by decide)
private lemma b_1_1_2_2_15 : barrier 71270786665 70346908800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 71270786665 70346908800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 71270786665 70346908800 [] := by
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

private lemma row_1_1_2_2 : certified 1207979435 1172448480 [59] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 636887074471 (by decide)) (takeCase (fun _ => quick 3178798181957 (by decide)) (takeCase (fun _ => quick 768274656483007 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 51943115705 50415904000 [59] := branch (takeCase (fun _ => quick 544943540279 (by decide)) (takeCase (fun _ => quick 3672848988981 (by decide)) (takeCase (fun _ => quick 812803709754959 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 2233553975315 2167884491360 [59] := branch (takeCase (fun _ => quick 1800966040613 (by decide)) (takeCase (fun _ => quick 1121238337496575 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 96042820938545 93219033747840 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [43, 59] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_61 : safe 38121583565 37610496000 1 61 44 :=
  scan_sound 38121583565 37610496000 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(166396490263,0),(3,0),(408147326819,0),(5,0),(3,0),(321807270593,0),(7,0),(3,0),(5,0),(151648653241,0),(3,0),(277763597477,0),(65,0),(3,0),(591613833611,0),(364204889053,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(380224962151,0),(3,0),(890453494067,0),(7,0),(3,0),(115,0),(536155771243,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 38121583565 37610496000 1 := block (n:=44) z_1_1_3_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_61 : safe 38121583565 37610496000 2 61 44 :=
  scan_sound 38121583565 37610496000 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(32583686842537,0),(7,0),(3,0),(5,0),(42826890366553,0),(3,0),(73471465402177,0),(64012157030953,0),(3,0),(65,0),(15755238144817,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(18851597618713,0),(3,0),(99907050362257,0),(7,0),(3,0),(13503328124233,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 38121583565 37610496000 2 := block (n:=44) z_1_1_3_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_61 : safe 38121583565 37610496000 3 61 44 :=
  scan_sound 38121583565 37610496000 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(1542575868525943,0),(3,0),(65,0),(5,0),(3,0),(4859732710785233,0),(7,0),(3,0),(5,0),(1765916737638649,0),(3,0),(6598112344821677,0),(65,0),(3,0),(6208917727024739,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10571660217820519,0),(3,0),(76832891981147,0),(7,0),(3,0),(115,0),(19880452007683,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 38121583565 37610496000 3 := block (n:=44) z_1_1_3_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_61 : safe 38121583565 37610496000 4 61 19 :=
  scan_sound 38121583565 37610496000 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(180472629695241817,0),(3,0),(266172329920947337,0),(5,0),(3,0),(216932207197123897,0),(7,0),(3,0),(5,0),(658155621547857817,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 38121583565 37610496000 4 := block (n:=19) z_1_1_3_1_14_61 (by decide)
private lemma b_1_1_3_1_15 : barrier 38121583565 37610496000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 38121583565 37610496000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 38121583565 37610496000 [] := by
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

private lemma row_1_1_3_1 : certified 646128535 626841600 [59] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 238479494843 (by decide)) (takeCase (fun _ => quick 25301877330817 (by decide)) (takeCase (fun _ => quick 1507256532706163 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 27783527005 26968435200 [59] := branch (takeCase (fun _ => quick 272253307339 (by decide)) (takeCase (fun _ => quick 9081458403761 (by decide)) (takeCase (fun _ => quick 15456361666819 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1194691661215 1159656960000 [59] := branch (takeCase (fun _ => quick 7744782466273 (by decide)) (takeCase (fun _ => quick 21665507590547 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 51371741432245 49865263526400 [59] := branch (takeCase (fun _ => quick 474833245803811 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [43, 59] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 14860956305 14417406080 [59] := branch (takeCase (fun _ => quick 122071137359 (by decide)) (takeCase (fun _ => quick 8107876808445 (by decide)) (takeCase (fun _ => quick 407544775884839 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 639021121115 620276129760 [59] := branch (takeCase (fun _ => quick 959965646573 (by decide)) (takeCase (fun _ => quick 419743460511607 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 27477908207945 26672201248000 [59] := branch (takeCase (fun _ => quick 79090945975751 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 1181550052941635 1146904981332320 [59] := branch (takeCase (fun _ => quick 2658719852426837 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [43, 59] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 341801995015 331600389120 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 14697485785645 14266353104640 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 631991888782735 613460719872000 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [43, 59] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7861445885345 7626808999040 [59] := branch (takeCase (fun _ => quick 17816278711391 (by decide)) (takeCase (fun _ => quick 4937613727316013 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 338042173069835 328126123526880 [59] := branch (takeCase (fun _ => quick 360793150516637 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [43, 59] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 180813255362935 175416607027200 [59] := branch (takeCase (fun _ => quick 172192661813497 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [43, 59] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [43, 59] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [43, 59] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 43, 59] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_61 : safe 1369206215 1351848960 1 61 48 :=
  scan_sound 1369206215 1351848960 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(20540305213,1),(3,0),(13856358017,0),(5,0),(3,0),(12065544203,0),(7,0),(3,0),(5,0),(25124102323,1),(3,0),(3468553175,0),(65,0),(3,0),(7261377593,0),(11761634623,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(8060984945,0),(7,0),(3,0),(115,0),(12685441753,0),(3,0),(11,0),(5,0),(3,0),(39270252743,1),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_157 : safe 1369206215 1351848960 1 157 1 :=
  scan_sound 1369206215 1351848960 1 157 [(25310954287,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1369206215 1351848960 1 := block (n:=49) (join z_1_2_1_1_11_61 z_1_2_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_61 : safe 1369206215 1351848960 2 61 48 :=
  scan_sound 1369206215 1351848960 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(2063695032067,0),(7,0),(3,0),(5,0),(979914685843,0),(3,0),(1527811051915,0),(2659719994243,0),(3,0),(65,0),(1939673820379,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(2407349542651,0),(7,0),(3,0),(1903962293731,0),(65,0),(3,0),(11,0),(5,0),(3,0),(2337699324139,0),(3076673287843,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_157 : safe 1369206215 1351848960 2 157 1 :=
  scan_sound 1369206215 1351848960 2 157 [(2244493971259,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1369206215 1351848960 2 := block (n:=49) (join z_1_2_1_1_12_61 z_1_2_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_61 : safe 1369206215 1351848960 3 61 48 :=
  scan_sound 1369206215 1351848960 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(113077222773853,0),(3,0),(65,0),(5,0),(3,0),(68819267217083,0),(7,0),(3,0),(5,0),(3338089557619,0),(3,0),(69584235006767,0),(65,0),(3,0),(190236045566849,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(563075387527721,0),(7,0),(3,0),(115,0),(167065566982753,0),(3,0),(11,0),(5,0),(3,0),(781488460546943,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_157 : safe 1369206215 1351848960 3 157 1 :=
  scan_sound 1369206215 1351848960 3 157 [(206001854338999,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1369206215 1351848960 3 := block (n:=49) (join z_1_2_1_1_13_61 z_1_2_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_61 : safe 1369206215 1351848960 4 61 48 :=
  scan_sound 1369206215 1351848960 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(4670752392207763,0),(3,0),(12468376334222755,0),(5,0),(3,0),(9756843118713139,0),(7,0),(3,0),(5,0),(6644734344428371,0),(3,0),(4171997269272067,0),(3819331735015987,0),(3,0),(614670081791683,0),(3536158159193251,0),(3,0),(8897132337731731,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(69446356234288867,0),(7,0),(3,0),(88146752916783859,0),(17137009225314883,0),(3,0),(11,0),(5,0),(3,0),(96797306229841603,0),(36872293700892787,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_157 : safe 1369206215 1351848960 4 157 1 :=
  scan_sound 1369206215 1351848960 4 157 [(96042373824975715,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1369206215 1351848960 4 := block (n:=49) (join z_1_2_1_1_14_61 z_1_2_1_1_14_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_61 : safe 1369206215 1351848960 5 61 10 :=
  scan_sound 1369206215 1351848960 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1369206215 1351848960 5 := block (n:=10) z_1_2_1_1_15_61 (by decide)
private lemma b_1_2_1_1_16 : barrier 1369206215 1351848960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1369206215 1351848960 [] := by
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

private lemma row_1_2_1_1 : certified 23206885 22530816 [59] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 69100735049 (by decide)) (takeCase (fun _ => quick 285281351755 (by decide)) (takeCase (fun _ => quick 187936020483377 (by decide)) (takeCase (fun _ => quick 1940729900940163 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_61 : safe 58875867245 58160229120 1 61 48 :=
  scan_sound 58875867245 58160229120 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(656002139651,0),(5,0),(3,0),(497286578081,0),(7,0),(3,0),(5,0),(282631990681,0),(3,0),(665546177285,0),(65,0),(3,0),(210124445483,0),(392168252221,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1113557692883,0),(7,0),(3,0),(115,0),(937666507531,0),(3,0),(11,0),(5,0),(3,0),(1297080620501,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_157 : safe 58875867245 58160229120 1 157 4 :=
  scan_sound 58875867245 58160229120 1 157 [(1067397804301,0),(3,0),(7,0),(1160698137523,0)] (by decide)
private lemma b_1_2_1_2_11 : barrier 58875867245 58160229120 1 := block (n:=52) (join z_1_2_1_2_11_61 z_1_2_1_2_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_61 : safe 58875867245 58160229120 2 61 48 :=
  scan_sound 58875867245 58160229120 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(55850516702089,0),(7,0),(3,0),(5,0),(20572447960633,0),(3,0),(110074880760097,0),(103675010993929,0),(3,0),(65,0),(138171279207697,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(142839279055729,0),(7,0),(3,0),(72329310888745,0),(65,0),(3,0),(11,0),(5,0),(3,0),(57166158328129,0),(65891711836777,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_157 : safe 58875867245 58160229120 2 157 4 :=
  scan_sound 58875867245 58160229120 2 157 [(152793868789297,0),(3,0),(7,0),(95,0)] (by decide)
private lemma b_1_2_1_2_12 : barrier 58875867245 58160229120 2 := block (n:=52) (join z_1_2_1_2_12_61 z_1_2_1_2_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_61 : safe 58875867245 58160229120 3 61 48 :=
  scan_sound 58875867245 58160229120 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(3569850872017841,0),(7,0),(3,0),(5,0),(5674698424029913,0),(3,0),(5222911583451917,0),(65,0),(3,0),(10322996777642243,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(19109424187932923,0),(7,0),(3,0),(115,0),(27324801193844131,0),(3,0),(11,0),(5,0),(3,0),(13638579157474301,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_157 : safe 58875867245 58160229120 3 157 4 :=
  scan_sound 58875867245 58160229120 3 157 [(43120287011734693,0),(3,0),(7,0),(16293401827342747,0)] (by decide)
private lemma b_1_2_1_2_13 : barrier 58875867245 58160229120 3 := block (n:=52) (join z_1_2_1_2_13_61 z_1_2_1_2_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_14_61 : safe 58875867245 58160229120 4 61 15 :=
  scan_sound 58875867245 58160229120 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(201058182600915817,0),(5,0),(3,0),(128691154518612505,0)] (by decide)
private lemma b_1_2_1_2_14 : barrier 58875867245 58160229120 4 := block (n:=15) z_1_2_1_2_14_61 (by decide)
private lemma b_1_2_1_2_15 : barrier 58875867245 58160229120 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_2_16 : barrier 58875867245 58160229120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_2_1 : certified 58875867245 58160229120 [] := by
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

private lemma row_1_2_1_2 : certified 997896055 969337152 [59] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ => quick 1652268459803 (by decide)) (takeCase (fun _ => quick 12720883095649 (by decide)) (takeCase (fun _ => quick 1845521041155923 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 42909530365 41682009600 [59] := branch (takeCase (fun _ => quick 222085128043 (by decide)) (takeCase (fun _ => quick 6639257493137 (by decide)) (takeCase (fun _ => quick 1530503825053603 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1845109805695 1792326924864 [59] := branch (takeCase (fun _ => quick 17273396153281 (by decide)) (takeCase (fun _ => quick 5817639155930675 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 79339721644885 77070058281216 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [43, 59] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_61 : safe 31491742945 31148853120 1 61 48 :=
  scan_sound 31491742945 31148853120 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(507880935365,0),(3,0),(484559432257,0),(65,0),(3,0),(388219954735,0),(181972608281,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(758220514999,0),(7,0),(3,0),(115,0),(105946779791,0),(3,0),(11,0),(5,0),(3,0),(386910885841,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_157 : safe 31491742945 31148853120 1 157 14 :=
  scan_sound 31491742945 31148853120 1 157 [(131654799785,0),(3,0),(7,0),(809790212375,0),(3,0),(763982796499,0),(13,0),(3,0),(661648728793,0),(5,0),(3,0),(684366671431,0),(65,0),(3,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 31491742945 31148853120 1 := block (n:=62) (join z_1_2_2_1_11_61 z_1_2_2_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_61 : safe 31491742945 31148853120 2 61 48 :=
  scan_sound 31491742945 31148853120 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(44489202036581,0),(3,0),(43324278663341,0),(45761303567093,0),(3,0),(65,0),(2010741922781,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(24769649283773,0),(7,0),(3,0),(21178553461013,0),(65,0),(3,0),(11,0),(5,0),(3,0),(77380236247757,0),(136605108853973,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_157 : safe 31491742945 31148853120 2 157 14 :=
  scan_sound 31491742945 31148853120 2 157 [(132525638008061,0),(3,0),(7,0),(95,0),(3,0),(86355350758517,0),(13,0),(3,0),(14936980857437,0),(5,0),(3,0),(22841501124509,0),(153078297986573,0),(3,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 31491742945 31148853120 2 := block (n:=62) (join z_1_2_2_1_12_61 z_1_2_2_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_61 : safe 31491742945 31148853120 3 61 48 :=
  scan_sound 31491742945 31148853120 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(4441103055671813,0),(3,0),(1305788443659433,0),(65,0),(3,0),(5341346137037863,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(288562975924159,0),(7,0),(3,0),(115,0),(8441889849400391,0),(3,0),(11,0),(5,0),(3,0),(4206541566772441,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_157 : safe 31491742945 31148853120 3 157 14 :=
  scan_sound 31491742945 31148853120 3 157 [(17177585334466913,0),(3,0),(7,0),(24165406431426527,0),(3,0),(6506965675110403,0),(13,0),(3,0),(20025110224696177,0),(5,0),(3,0),(10532721274864111,0),(65,0),(3,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 31491742945 31148853120 3 := block (n:=62) (join z_1_2_2_1_13_61 z_1_2_2_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_61 : safe 31491742945 31148853120 4 61 21 :=
  scan_sound 31491742945 31148853120 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(32929852243192997,0),(3,0),(180716521567811189,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 31491742945 31148853120 4 := block (n:=21) z_1_2_2_1_14_61 (by decide)
private lemma b_1_2_2_1_15 : barrier 31491742945 31148853120 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 31491742945 31148853120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 31491742945 31148853120 [] := by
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

private lemma row_1_2_2_1 : certified 533758355 519147552 [59] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 1387909230559 (by decide)) (takeCase (fun _ => quick 773049762797 (by decide)) (takeCase (fun _ => quick 1532115735368791 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 22951609265 22335143544 [59] := branch (takeCase (fun _ => quick 164430173615 (by decide)) (takeCase (fun _ => quick 27947837143189 (by decide)) (takeCase (fun _ => quick 528997007948231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 986919198395 960422971200 [59] := branch (takeCase (fun _ => quick 4628203764941 (by decide)) (takeCase (fun _ => quick 540083584948759 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 42437525530985 41298199560408 [59] := branch (takeCase (fun _ => quick 52260934499495 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [43, 59] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 12276442165 11941332480 [59] := branch (takeCase (fun _ => quick 29261126563 (by decide)) (takeCase (fun _ => quick 5208859909049 (by decide)) (takeCase (fun _ => quick 204388211898523 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 527887013095 513748690560 [59] := branch (takeCase (fun _ => quick 3420016669801 (by decide)) (takeCase (fun _ => quick 321593244314411 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 22699141563085 22091465088000 [59] := branch (takeCase (fun _ => quick 176187201435067 (by decide)) (takeCase (fun _ => quick 14894206305834113 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 976063087212655 949933270177920 [59] := branch (takeCase (fun _ => quick 11131297654569649 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [43, 59] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 282358169795 274651585824 [59] := branch (takeCase (fun _ => quick 3142438262357 (by decide)) (takeCase (fun _ => quick 235131743572687 (by decide)) (takeCase (fun _ => quick 1662243111873821 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 12141401301185 11816260271928 [59] := branch (takeCase (fun _ => quick 65336219470559 (by decide)) (takeCase (fun _ => quick 29326662081301693 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 522080255950955 508105433774400 [59] := branch (takeCase (fun _ => quick 3323588316684029 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [43, 59] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6494237905285 6316987412736 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 279252229927255 271774026643392 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [43, 59] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 149367471821555 145290711431712 [59] := branch (takeCase (fun _ => quick 336437012637317 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [43, 59] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [43, 59] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 43, 59] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_61 : safe 26014918085 25688678400 1 61 48 :=
  scan_sound 26014918085 25688678400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(112402161007,0),(3,0),(35675894171,0),(5,0),(3,0),(260832059177,0),(7,0),(3,0),(5,0),(264849916129,0),(3,0),(435860225453,0),(65,0),(3,0),(273132747779,0),(270006545317,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(498414701119,0),(3,0),(521474023403,0),(7,0),(3,0),(115,0),(113412493027,0),(3,0),(11,0),(5,0),(3,0),(122696825597,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_157 : safe 26014918085 25688678400 1 157 1 :=
  scan_sound 26014918085 25688678400 1 157 [(506258181109,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 26014918085 25688678400 1 := block (n:=49) (join z_1_3_1_1_11_61 z_1_3_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_61 : safe 26014918085 25688678400 2 61 48 :=
  scan_sound 26014918085 25688678400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(1392197516113,0),(7,0),(3,0),(5,0),(27145758773377,0),(3,0),(25932534415273,0),(44899453903057,0),(3,0),(65,0),(40408364352793,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(62690448922177,0),(3,0),(159642343033,0),(7,0),(3,0),(56503209455857,0),(65,0),(3,0),(11,0),(5,0),(3,0),(40521799962313,0),(47375372638513,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_157 : safe 26014918085 25688678400 2 157 1 :=
  scan_sound 26014918085 25688678400 2 157 [(38940159827257,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 26014918085 25688678400 2 := block (n:=49) (join z_1_3_1_1_12_61 z_1_3_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_61 : safe 26014918085 25688678400 3 61 48 :=
  scan_sound 26014918085 25688678400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(2612930387473337,0),(7,0),(3,0),(5,0),(1614635747427361,0),(3,0),(27176000164853,0),(65,0),(3,0),(5354221980297371,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6617671282870591,0),(3,0),(5709670458147923,0),(7,0),(3,0),(115,0),(6312695501961787,0),(3,0),(11,0),(5,0),(3,0),(5485772104836197,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_157 : safe 26014918085 25688678400 3 157 1 :=
  scan_sound 26014918085 25688678400 3 157 [(19325466517497421,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 26014918085 25688678400 3 := block (n:=49) (join z_1_3_1_1_13_61 z_1_3_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_61 : safe 26014918085 25688678400 4 61 23 :=
  scan_sound 26014918085 25688678400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(193223013416200753,0),(5,0),(3,0),(53954476435677793,0),(7,0),(3,0),(5,0),(245483583467232193,0),(3,0),(102355158991823953,0),(512282263052672353,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 26014918085 25688678400 4 := block (n:=23) z_1_3_1_1_14_61 (by decide)
private lemma b_1_3_1_1_15 : barrier 26014918085 25688678400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 26014918085 25688678400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 26014918085 25688678400 [] := by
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

private lemma row_1_3_1_1 : certified 440930815 428144640 [59] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 11186322611 (by decide)) (takeCase (fun _ => quick 1901771521513 (by decide)) (takeCase (fun _ => quick 342205331012651 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 18960025045 18419950080 [59] := branch (takeCase (fun _ => quick 110581077571 (by decide)) (takeCase (fun _ => quick 2003030120345 (by decide)) (takeCase (fun _ => quick 264757292506171 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 815281076935 792067584000 [59] := branch (takeCase (fun _ => quick 6213515687497 (by decide)) (takeCase (fun _ => quick 187854865956683 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 35057086308205 34058915842560 [59] := branch (takeCase (fun _ => quick 185801798362459 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 1507454711252815 1464533390960640 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [43, 59] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 10141408745 9865166080 [59] := branch (takeCase (fun _ => quick 60919748711 (by decide)) (takeCase (fun _ => quick 1488532376773 (by decide)) (takeCase (fun _ => quick 209961347584511 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 436080576035 424426349760 [59] := branch (takeCase (fun _ => quick 3526221807797 (by decide)) (takeCase (fun _ => quick 1197804582031 (by decide)) (takeCase (fun _ => quick 9722881272145277 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 18751464769505 18250557248000 [59] := branch (takeCase (fun _ => quick 6021252270239 (by decide)) (takeCase (fun _ => quick 9270828340445421 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 806312985088715 784774185872320 [59] := branch (takeCase (fun _ => quick 1582932991170653 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [43, 59] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 233252401135 226916659200 [59] := branch (takeCase (fun _ => quick 1021121015857 (by decide)) (takeCase (fun _ => quick 36171669223043 (by decide)) (takeCase (fun _ => quick 688025945220697 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 10029853248805 9762573542400 [59] := branch (takeCase (fun _ => quick 36032974145299 (by decide)) (takeCase (fun _ => quick 1353306299716361 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 431283689698615 419795819520000 [59] := branch (takeCase (fun _ => quick 3467003857860793 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [43, 59] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5364805226105 5219101000960 [59] := branch (takeCase (fun _ => quick 505945795319 (by decide)) (takeCase (fun _ => quick 2459514345021813 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 230686624722515 224539958973120 [59] := branch (takeCase (fun _ => quick 421302453956453 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [43, 59] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 123390520200415 120039340861440 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [43, 59] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [43, 59] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 43, 59] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 8377685485 8134807296 [59] := branch (takeCase (fun _ => quick 72100778971 (by decide)) (takeCase (fun _ => quick 13698031484129 (by decide)) (takeCase (fun _ => quick 108308737954195 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 360240475855 349981595712 [59] := branch (takeCase (fun _ => quick 1588583324689 (by decide)) (takeCase (fun _ => quick 558490777851299 (by decide)) (takeCase (fun _ => quick 3447198726562873 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 15490340461765 15049393497600 [59] := branch (takeCase (fun _ => quick 40403044285363 (by decide)) (takeCase (fun _ => quick 4767363374429417 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 666084639855895 647124105278784 [59] := branch (takeCase (fun _ => quick 1573739896267417 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [43, 59] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 192686766155 187439518112 [59] := branch (takeCase (fun _ => quick 1532478588125 (by decide)) (takeCase (fun _ => quick 82315099605511 (by decide)) (takeCase (fun _ => quick 3590950897372133 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 8285530944665 8064159267864 [59] := branch (takeCase (fun _ => quick 78967093786583 (by decide)) (takeCase (fun _ => quick 3995830876222237 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 356277830620595 346763108507200 [59] := branch (takeCase (fun _ => quick 1627745473296581 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [43, 59] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4431795621565 4311447866880 [59] := branch (takeCase (fun _ => quick 9129512206123 (by decide)) (takeCase (fun _ => quick 353313470563793 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 190567211727295 185490245727360 [59] := branch (takeCase (fun _ => quick 1500213337217281 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [43, 59] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 101931299295995 99163639888544 [59] := branch (takeCase (fun _ => quick 845426746574477 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [43, 59] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [43, 59] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 43, 59] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 159176024215 154561397760 [59] := branch (takeCase (fun _ => quick 1197364167193 (by decide)) (takeCase (fun _ => quick 103302411786683 (by decide)) (takeCase (fun _ => quick 1884794402596993 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6844569041245 6649652862720 [59] := branch (takeCase (fun _ => quick 59696060884171 (by decide)) (takeCase (fun _ => quick 178568799674801 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 294316468773535 285938585856000 [59] := branch (takeCase (fun _ => quick 2783163077431777 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [43, 59] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3661048556945 3561352206720 [59] := branch (takeCase (fun _ => quick 39925539903311 (by decide)) (takeCase (fun _ => quick 764170255285117 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 157425087948635 153219084711840 [59] := branch (takeCase (fun _ => quick 1416803175603437 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [43, 59] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 84204116809735 81917540812800 [59] := branch (takeCase (fun _ => quick 556016585619337 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [43, 59] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [43, 59] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 43, 59] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3024344460085 2936666616576 [59] := branch (takeCase (fun _ => quick 11230588522147 (by decide)) (takeCase (fun _ => quick 944950841317817 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 130046811783655 126343406935872 [59] := branch (takeCase (fun _ => quick 892175875851625 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [43, 59] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 69559922581955 67665693290272 [59] := branch (takeCase (fun _ => quick 318925092620117 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [43, 59] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [43, 59] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 43, 59] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 57462544741615 55796665774080 [59] := branch (takeCase (fun _ => quick 156471530575153 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [43, 59] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2_1 : certified 1321638529057145 1285648173877760 [59] := branch (takeCase (fun _ => quick 10204250265735671 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [43, 59] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [43, 59] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 43, 59] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1091788350090685 1060136649766656 [59] := branch (takeCase (fun _ => quick 1926793480747 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [43, 59] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [43, 59] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 43, 59] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [43, 59] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 43, 59] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [43, 59] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 43, 59] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 43, 59] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_61 : safe 936825305 927590400 1 61 48 :=
  scan_sound 936825305 927590400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(8011651721,0),(65,0),(3,0),(7146284903,0),(3396706849,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8130240883,0),(3,0),(5599125551,0),(7,0),(3,0),(115,0),(16450667719,0),(3,0),(11,0),(5,0),(3,0),(4975014809,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_157 : safe 936825305 927590400 1 157 23 :=
  scan_sound 936825305 927590400 1 157 [(12279304753,0),(3,0),(7,0),(17452031887,0),(3,0),(4858700843,0),(13,0),(3,0),(23696679137,0),(5,0),(3,0),(4607599679,0),(65,0),(3,0),(5,0),(11,0),(3,0),(32757747251,0),(12276600397,0),(3,0),(30884253353,0),(12534789259,0),(3,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 936825305 927590400 1 := block (n:=71) (join z_2_1_1_1_11_61 z_2_1_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_61 : safe 936825305 927590400 2 61 48 :=
  scan_sound 936825305 927590400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(1948699726429,0),(3,0),(65,0),(1636794208261,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(605431424269,0),(3,0),(1568857266661,0),(7,0),(3,0),(1244770665469,0),(65,0),(3,0),(11,0),(5,0),(3,0),(3758607278581,0),(2914753662781,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_157 : safe 936825305 927590400 2 157 23 :=
  scan_sound 936825305 927590400 2 157 [(1568972710309,0),(3,0),(7,0),(95,0),(3,0),(38022530269,0),(13,0),(3,0),(1661038523269,0),(5,0),(3,0),(2026706086981,0),(686143376821,0),(3,0),(5,0),(11,0),(3,0),(845,0),(6738956919949,0),(3,0),(95,0),(6677572792861,0),(3,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 936825305 927590400 2 := block (n:=71) (join z_2_1_1_1_12_61 z_2_1_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_61 : safe 936825305 927590400 3 61 48 :=
  scan_sound 936825305 927590400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(183755759846687,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(131049760576627,0),(3,0),(142045241171831,0),(7,0),(3,0),(115,0),(83115251647039,0),(3,0),(11,0),(5,0),(3,0),(47765591639009,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_157 : safe 936825305 927590400 3 157 23 :=
  scan_sound 936825305 927590400 3 157 [(427728662266537,0),(3,0),(7,0),(578153324439703,0),(3,0),(580834657407707,0),(13,0),(3,0),(2903492546873,0),(5,0),(3,0),(418107505498919,0),(65,0),(3,0),(5,0),(11,0),(3,0),(63911088548531,0),(305798051486413,0),(3,0),(398033792035217,0),(156196313700859,0),(3,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 936825305 927590400 3 := block (n:=71) (join z_2_1_1_1_13_61 z_2_1_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_61 : safe 936825305 927590400 4 61 48 :=
  scan_sound 936825305 927590400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(19767233784512941,0),(3,0),(4433386451985181,0),(595497572809021,0),(3,0),(27581476699437901,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(18900524129008141,0),(3,0),(40646066186900221,0),(7,0),(3,0),(18946051995372781,0),(31397442749900701,0),(3,0),(11,0),(5,0),(3,0),(73643493694813981,0),(23244728191986541,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_157 : safe 936825305 927590400 4 157 23 :=
  scan_sound 936825305 927590400 4 157 [(70575712260241021,0),(3,0),(7,0),(75162191274304381,0),(3,0),(102134316429598381,0),(13,0),(3,0),(74428079312855101,0),(5,0),(3,0),(77108427110870461,0),(57250965909041821,0),(3,0),(5,0),(11,0),(3,0),(148546719565901581,0),(256220627912087821,0),(3,0),(104760885123179101,0),(198175319427103021,0),(3,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 936825305 927590400 4 := block (n:=71) (join z_2_1_1_1_14_61 z_2_1_1_1_14_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_61 : safe 936825305 927590400 5 61 12 :=
  scan_sound 936825305 927590400 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 936825305 927590400 5 := block (n:=12) z_2_1_1_1_15_61 (by decide)
private lemma b_2_1_1_1_16 : barrier 936825305 927590400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 936825305 927590400 [] := by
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
private lemma z_2_1_1_1_21_61 : safe 55272692995 54743293440 1 61 48 :=
  scan_sound 55272692995 54743293440 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(674178113221,0),(664218586451,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(113509681193,0),(3,0),(629896080541,0),(7,0),(3,0),(115,0),(1111617022181,0),(3,0),(11,0),(5,0),(3,0),(1402946888251,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_157 : safe 55272692995 54743293440 1 157 26 :=
  scan_sound 55272692995 54743293440 1 157 [(224319624323,0),(3,0),(7,0),(1341289026749,0),(3,0),(820603034833,0),(13,0),(3,0),(1655251526035,0),(5,0),(3,0),(466857306061,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1245777724009,0),(1654022732567,0),(3,0),(459213770347,0),(16102025201,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 55272692995 54743293440 1 := block (n:=74) (join z_2_1_1_1_21_61 z_2_1_1_1_21_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_61 : safe 55272692995 54743293440 2 61 48 :=
  scan_sound 55272692995 54743293440 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(99499568638655,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(139358180275031,0),(3,0),(181392991979615,0),(7,0),(3,0),(168457765723943,0),(65,0),(3,0),(11,0),(5,0),(3,0),(117317533347215,0),(230177256653543,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_157 : safe 55272692995 54743293440 2 157 26 :=
  scan_sound 55272692995 54743293440 2 157 [(16508519254943,0),(3,0),(7,0),(95,0),(3,0),(288226845853127,0),(13,0),(3,0),(168337537523519,0),(5,0),(3,0),(34344635841407,0),(80854636842191,0),(3,0),(5,0),(11,0),(3,0),(845,0),(323784857583575,0),(3,0),(95,0),(94748947924871,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 55272692995 54743293440 2 := block (n:=74) (join z_2_1_1_1_22_61 z_2_1_1_1_22_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_61 : safe 55272692995 54743293440 3 61 48 :=
  scan_sound 55272692995 54743293440 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(11396189949379693,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9667728411078953,0),(3,0),(14312827936323061,0),(7,0),(3,0),(115,0),(19558899329587661,0),(3,0),(11,0),(5,0),(3,0),(1865821052245651,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_157 : safe 55272692995 54743293440 3 157 26 :=
  scan_sound 55272692995 54743293440 3 157 [(29170404911156843,0),(3,0),(7,0),(5802128563109717,0),(3,0),(25193010058816993,0),(13,0),(3,0),(17920942957738267,0),(5,0),(3,0),(19599630388461061,0),(65,0),(3,0),(5,0),(11,0),(3,0),(30591477539917801,0),(27136988033530007,0),(3,0),(836327785344163,0),(68762868500296001,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 55272692995 54743293440 3 := block (n:=74) (join z_2_1_1_1_23_61 z_2_1_1_1_23_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_61 : safe 55272692995 54743293440 4 61 15 :=
  scan_sound 55272692995 54743293440 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 55272692995 54743293440 4 := block (n:=15) z_2_1_1_1_24_61 (by decide)
private lemma b_2_1_1_1_25 : barrier 55272692995 54743293440 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 55272692995 54743293440 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 55272692995 54743293440 [] := by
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

private lemma row_2_1_1_1 : certified 15878395 15459840 [59] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 68954619541 (by decide)) (takeCase (fun _ => quick 20528531347823 (by decide)) (takeCase (fun _ => quick 1209947818597981 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_61 : safe 40283488115 39907468800 1 61 48 :=
  scan_sound 40283488115 39907468800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(811696403381,0),(107172540643,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(180344780761,0),(3,0),(854544515597,0),(7,0),(3,0),(115,0),(568099275733,0),(3,0),(11,0),(5,0),(3,0),(689601682763,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_157 : safe 40283488115 39907468800 1 157 29 :=
  scan_sound 40283488115 39907468800 1 157 [(663613500691,0),(3,0),(7,0),(249610768429,0),(3,0),(1120544926721,0),(13,0),(3,0),(430890472739,0),(5,0),(3,0),(1162605409853,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1417012321817,0),(354312635239,0),(3,0),(92277882491,0),(1362613914913,0),(3,0),(7,0),(5,0),(3,0),(11,0),(621482666077,0),(3,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 40283488115 39907468800 1 := block (n:=77) (join z_2_1_1_2_11_61 z_2_1_1_2_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_61 : safe 40283488115 39907468800 2 61 48 :=
  scan_sound 40283488115 39907468800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(83945355321487,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(115870587497383,0),(3,0),(3817777902127,0),(7,0),(3,0),(33627288380023,0),(65,0),(3,0),(11,0),(5,0),(3,0),(141928014812767,0),(165401491295287,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_157 : safe 40283488115 39907468800 2 157 29 :=
  scan_sound 40283488115 39907468800 2 157 [(42370402415983,0),(3,0),(7,0),(95,0),(3,0),(154499896398103,0),(13,0),(3,0),(219357191665423,0),(5,0),(3,0),(59639668263247,0),(141550022756767,0),(3,0),(5,0),(11,0),(3,0),(845,0),(141705193322023,0),(3,0),(95,0),(134176038167767,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 40283488115 39907468800 2 := block (n:=77) (join z_2_1_1_2_12_61 z_2_1_1_2_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_61 : safe 40283488115 39907468800 3 61 48 :=
  scan_sound 40283488115 39907468800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12277153146704089,0),(3,0),(7387788356086757,0),(7,0),(3,0),(115,0),(6248954619635773,0),(3,0),(11,0),(5,0),(3,0),(10943443993072163,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_157 : safe 40283488115 39907468800 3 157 29 :=
  scan_sound 40283488115 39907468800 3 157 [(28439802770408059,0),(3,0),(7,0),(12634091782289221,0),(3,0),(30363242544402449,0),(13,0),(3,0),(27475958302125611,0),(5,0),(3,0),(29917886422476533,0),(65,0),(3,0),(5,0),(11,0),(3,0),(969220237685657,0),(34194303500047591,0),(3,0),(35826864375604019,0),(62824952743712113,0),(3,0),(7,0),(5,0),(3,0),(11,0),(54586941288049237,0),(3,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 40283488115 39907468800 3 := block (n:=77) (join z_2_1_1_2_13_61 z_2_1_1_2_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_61 : safe 40283488115 39907468800 4 61 18 :=
  scan_sound 40283488115 39907468800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 40283488115 39907468800 4 := block (n:=18) z_2_1_1_2_14_61 (by decide)
private lemma b_2_1_1_2_15 : barrier 40283488115 39907468800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 40283488115 39907468800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 40283488115 39907468800 [] := by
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

private lemma row_2_1_1_2 : certified 682770985 665124480 [59] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 318334656005 (by decide)) (takeCase (fun _ => quick 23533560715327 (by decide)) (takeCase (fun _ => quick 1073105637860813 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 29359152355 28600704000 [59] := branch (takeCase (fun _ => quick 183796917109 (by decide)) (takeCase (fun _ => quick 7741883995151 (by decide)) (takeCase (fun _ => quick 1112064637859389 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1262443551265 1229830623360 [59] := branch (takeCase (fun _ => quick 13930670761183 (by decide)) (takeCase (fun _ => quick 532210813720877 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 54285072704395 52882717155840 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [43, 59] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_61 : safe 21546982015 21373228800 1 61 48 :=
  scan_sound 21546982015 21373228800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(514254702341,0),(3,0),(251471217577,0),(7,0),(3,0),(115,0),(151751161553,0),(3,0),(11,0),(5,0),(3,0),(71852498383,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_157 : safe 21546982015 21373228800 1 157 46 :=
  scan_sound 21546982015 21373228800 1 157 [(14499495671,0),(3,0),(7,0),(324520097609,0),(3,0),(384322399501,0),(13,0),(3,0),(156173817799,0),(5,0),(3,0),(480349352473,0),(65,0),(3,0),(5,0),(11,0),(3,0),(36850137157,0),(555583023419,0),(3,0),(522386453311,0),(319084911533,0),(3,0),(7,0),(5,0),(3,0),(11,0),(412038174137,0),(3,0),(5,0),(7,0),(3,0),(13,0),(604479769829,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(936031884853,0),(458230322987,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 21546982015 21373228800 1 := block (n:=94) (join z_2_1_2_1_11_61 z_2_1_2_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_61 : safe 21546982015 21373228800 2 61 48 :=
  scan_sound 21546982015 21373228800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(60471336946043,0),(3,0),(45784550429027,0),(7,0),(3,0),(48442345877003,0),(65,0),(3,0),(11,0),(5,0),(3,0),(58913219762387,0),(13109599240907,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_157 : safe 21546982015 21373228800 2 157 46 :=
  scan_sound 21546982015 21373228800 2 157 [(57094820466083,0),(3,0),(7,0),(95,0),(3,0),(55022751516203,0),(13,0),(3,0),(88718432795843,0),(5,0),(3,0),(61434095346947,0),(20899794596627,0),(3,0),(5,0),(11,0),(3,0),(845,0),(7063175964923,0),(3,0),(95,0),(32567723656427,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(129471590438843,0),(3,0),(84082735333283,0),(50237939199347,0),(3,0),(130418124645323,0),(5,0),(3,0),(95,0),(121039773137627,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 21546982015 21373228800 2 := block (n:=94) (join z_2_1_2_1_12_61 z_2_1_2_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_61 : safe 21546982015 21373228800 3 61 48 :=
  scan_sound 21546982015 21373228800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8267862626847749,0),(3,0),(788090683994017,0),(7,0),(3,0),(115,0),(3772877861613593,0),(3,0),(11,0),(5,0),(3,0),(12262437743875783,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_157 : safe 21546982015 21373228800 3 157 46 :=
  scan_sound 21546982015 21373228800 3 157 [(2599835102886719,0),(3,0),(7,0),(9870816206373761,0),(3,0),(8848442669074909,0),(13,0),(3,0),(12255462581621551,0),(5,0),(3,0),(10553282723843953,0),(65,0),(3,0),(5,0),(11,0),(3,0),(17376121695276997,0),(5990344123615931,0),(3,0),(22367067012246679,0),(18371346738892733,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4594990501542737,0),(3,0),(5,0),(7,0),(3,0),(13,0),(29691429927393701,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(28406948261878667,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 21546982015 21373228800 3 := block (n:=94) (join z_2_1_2_1_13_61 z_2_1_2_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_61 : safe 21546982015 21373228800 4 61 25 :=
  scan_sound 21546982015 21373228800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 21546982015 21373228800 4 := block (n:=25) z_2_1_2_1_14_61 (by decide)
private lemma b_2_1_2_1_15 : barrier 21546982015 21373228800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 21546982015 21373228800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 21546982015 21373228800 [] := by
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

private lemma row_2_1_2_1 : certified 365203085 356220480 [59] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 16006270465 (by decide)) (takeCase (fun _ => quick 9621222542387 (by decide)) (takeCase (fun _ => quick 508920675008233 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 15703732655 15325576560 [59] := branch (takeCase (fun _ => quick 82991321009 (by decide)) (takeCase (fun _ => quick 7567565853571 (by decide)) (takeCase (fun _ => quick 498753949629209 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 675260504165 659007888000 [59] := branch (takeCase (fun _ => quick 6274654118483 (by decide)) (takeCase (fun _ => quick 47561619780937 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 29036201679095 28337347279920 [59] := branch (takeCase (fun _ => quick 60172260225401 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 1248556672201085 1218505941132480 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [43, 59] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8399670955 8193715200 [59] := branch (takeCase (fun _ => quick 43596999229 (by decide)) (takeCase (fun _ => quick 5189388251111 (by decide)) (takeCase (fun _ => quick 192341622845509 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 361185851065 352515974400 [59] := branch (takeCase (fun _ => quick 2309406920503 (by decide)) (takeCase (fun _ => quick 62298243446837 (by decide)) (takeCase (fun _ => quick 10830084937699663 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 15530991595795 15158373120000 [59] := branch (takeCase (fun _ => quick 24222170122021 (by decide)) (takeCase (fun _ => quick 1896902867673119 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 667832638619185 651810230380800 [59] := branch (takeCase (fun _ => quick 4198905213924847 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [43, 59] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 193192431965 188456093760 [59] := branch (takeCase (fun _ => quick 588304393163 (by decide)) (takeCase (fun _ => quick 38435849361457 (by decide)) (takeCase (fun _ => quick 6456026490728963 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 8307274574495 8107895124720 [59] := branch (takeCase (fun _ => quick 80805167476961 (by decide)) (takeCase (fun _ => quick 5057452978885171 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 357212806703285 348643773456000 [59] := branch (takeCase (fun _ => quick 3797639911713827 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [43, 59] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4443425935195 4334490800640 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 191067315213385 186481615582080 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [43, 59] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 102198796509485 99693289058880 [59] := branch (takeCase (fun _ => quick 225146087674907 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [43, 59] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [43, 59] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 43, 59] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_61 : safe 17799680795 17670597120 1 61 48 :=
  scan_sound 17799680795 17670597120 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(390932233981,0),(3,0),(11,0),(5,0),(3,0),(493251730211,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_157 : safe 17799680795 17670597120 1 157 48 :=
  scan_sound 17799680795 17670597120 1 157 [(303792586027,0),(3,0),(7,0),(546806454805,0),(3,0),(182582890121,0),(13,0),(3,0),(221601663419,0),(5,0),(3,0),(46905184421,0),(65,0),(3,0),(5,0),(11,0),(3,0),(50841468257,0),(425334125599,0),(3,0),(545074339283,0),(70961313961,0),(3,0),(7,0),(5,0),(3,0),(11,0),(555069563845,0),(3,0),(5,0),(7,0),(3,0),(13,0),(568941020545,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(726279371921,0),(560410241359,0),(3,0),(5,0),(13,0),(3,0),(261041969645,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_253 : safe 17799680795 17670597120 1 253 12 :=
  scan_sound 17799680795 17670597120 1 253 [(11,0),(3,0),(215,0),(7,0),(3,0),(906719401193,0),(5,0),(3,0),(941674736411,0),(106358812849,0),(3,0),(5,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 17799680795 17670597120 1 := block (n:=108) (join z_2_2_1_1_11_61 (join z_2_2_1_1_11_157 z_2_2_1_1_11_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_61 : safe 17799680795 17670597120 2 61 48 :=
  scan_sound 17799680795 17670597120 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(65,0),(3,0),(11,0),(5,0),(3,0),(64959832454359,0),(51587939377519,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_157 : safe 17799680795 17670597120 2 157 48 :=
  scan_sound 17799680795 17670597120 2 157 [(69417555499111,0),(3,0),(7,0),(95,0),(3,0),(82707995113807,0),(13,0),(3,0),(54861089898247,0),(5,0),(3,0),(79498343601991,0),(64946910792727,0),(3,0),(5,0),(11,0),(3,0),(845,0),(75119381127391,0),(3,0),(95,0),(115305637999375,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(153684415924639,0),(3,0),(119282488935271,0),(103761464905975,0),(3,0),(4397158021231,0),(5,0),(3,0),(95,0),(120311874622015,0),(3,0),(5,0),(13,0),(3,0),(215,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_253 : safe 17799680795 17670597120 2 253 12 :=
  scan_sound 17799680795 17670597120 2 253 [(11,0),(3,0),(184337318981983,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(5675405801023,0),(3,0),(5,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 17799680795 17670597120 2 := block (n:=108) (join z_2_2_1_1_12_61 (join z_2_2_1_1_12_157 z_2_2_1_1_12_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_61 : safe 17799680795 17670597120 3 61 48 :=
  scan_sound 17799680795 17670597120 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(8596424904004261,0),(3,0),(11,0),(5,0),(3,0),(356953788711611,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_157 : safe 17799680795 17670597120 3 157 48 :=
  scan_sound 17799680795 17670597120 3 157 [(11014585550023123,0),(3,0),(7,0),(12539221176659437,0),(3,0),(12916038091909913,0),(13,0),(3,0),(5341916384547587,0),(5,0),(3,0),(18836876303745821,0),(65,0),(3,0),(5,0),(11,0),(3,0),(7581323036262113,0),(14466851674740127,0),(3,0),(4931736445580363,0),(27470111123639161,0),(3,0),(7,0),(5,0),(3,0),(11,0),(5329652547752317,0),(3,0),(5,0),(7,0),(3,0),(13,0),(37888289005237057,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(32918860466971183,0),(3,0),(5,0),(13,0),(3,0),(52969074917213429,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_253 : safe 17799680795 17670597120 3 253 12 :=
  scan_sound 17799680795 17670597120 3 253 [(11,0),(3,0),(215,0),(7,0),(3,0),(53951148850519097,0),(5,0),(3,0),(62218265680959011,0),(54412823391181777,0),(3,0),(5,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 17799680795 17670597120 3 := block (n:=108) (join z_2_2_1_1_13_61 (join z_2_2_1_1_13_157 z_2_2_1_1_13_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_61 : safe 17799680795 17670597120 4 61 27 :=
  scan_sound 17799680795 17670597120 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 17799680795 17670597120 4 := block (n:=27) z_2_2_1_1_14_61 (by decide)
private lemma b_2_2_1_1_15 : barrier 17799680795 17670597120 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 17799680795 17670597120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 17799680795 17670597120 [] := by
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

private lemma row_2_2_1_1 : certified 301689505 294509952 [59] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 268770129581 (by decide)) (takeCase (fun _ => quick 11510465238967 (by decide)) (takeCase (fun _ => quick 1058199912102581 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 12972648715 12670621344 [59] := branch (takeCase (fun _ => quick 79588771357 (by decide)) (takeCase (fun _ => quick 26605788171335 (by decide)) (takeCase (fun _ => quick 517722833998501 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 557823894745 544843411200 [59] := branch (takeCase (fun _ => quick 1542370196311 (by decide)) (takeCase (fun _ => quick 310948883907989 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 23986427474035 23428273375008 [59] := branch (takeCase (fun _ => quick 152002359871237 (by decide)) (takeCase (fun _ => quick 73154778843681695 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 1031416381383505 1007415761818752 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [43, 59] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6938858615 6786000144 [59] := branch (takeCase (fun _ => quick 19706167865 (by decide)) (takeCase (fun _ => quick 2955119489275 (by decide)) (takeCase (fun _ => quick 159651059310305 (by decide)) (takeCase (fun _ => quick 64179761544954259 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 298370920445 291952233468 [59] := branch (takeCase (fun _ => quick 1554509702843 (by decide)) (takeCase (fun _ => quick 506231933712073 (by decide)) (takeCase (fun _ => quick 8583533993169635 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 12829949579135 12554100266400 [59] := branch (takeCase (fun _ => quick 66466889208257 (by decide)) (takeCase (fun _ => quick 2500626642348403 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 551687831902805 539826465682476 [59] := branch (takeCase (fun _ => quick 578564254779923 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [43, 59] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 159593748145 156090274560 [59] := branch (takeCase (fun _ => quick 519533632111 (by decide)) (takeCase (fun _ => quick 84551002193501 (by decide)) (takeCase (fun _ => quick 4350065258389831 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6862531170235 6715429312320 [59] := branch (takeCase (fun _ => quick 28141001655757 (by decide)) (takeCase (fun _ => quick 4096911610812119 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 295088840320105 288767007936000 [59] := branch (takeCase (fun _ => quick 636969151165159 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [43, 59] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3670656207335 3590088586128 [59] := branch (takeCase (fun _ => quick 14004486804329 (by decide)) (takeCase (fun _ => quick 7103744847989611 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 157838216915405 154455402125916 [59] := branch (takeCase (fun _ => quick 422620291986971 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [43, 59] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 84425092768705 82572049752192 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [43, 59] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [43, 59] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 43, 59] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5732100595 5596462080 [59] := branch (takeCase (fun _ => quick 3946608901 (by decide)) (takeCase (fun _ => quick 2498194766783 (by decide)) (takeCase (fun _ => quick 130189889176141 (by decide)) (takeCase (fun _ => quick 3987296530404119 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 246480325585 240775061760 [59] := branch (takeCase (fun _ => quick 2846797885327 (by decide)) (takeCase (fun _ => quick 77994075889853 (by decide)) (takeCase (fun _ => quick 7408248430013287 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 10598654000155 10353454848000 [59] := branch (takeCase (fun _ => quick 28835723060269 (by decide)) (takeCase (fun _ => quick 7174169478276791 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 455742122006665 445198685656320 [59] := branch (takeCase (fun _ => quick 5116392894003463 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [43, 59] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 131838313685 128951813760 [59] := branch (takeCase (fun _ => quick 149086147907 (by decide)) (takeCase (fun _ => quick 33050909688985 (by decide)) (takeCase (fun _ => quick 1737451068549947 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5669047488455 5547858714720 [59] := branch (takeCase (fun _ => quick 43562735506889 (by decide)) (takeCase (fun _ => quick 804388000453099 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 243769042003565 238560855456000 [59] := branch (takeCase (fun _ => quick 1833140009869403 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [43, 59] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 3032281214755 2966124902400 [59] := branch (takeCase (fun _ => quick 27143969956789 (by decide)) (takeCase (fun _ => quick 1564774231491791 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 130388092234465 127610782732800 [59] := branch (takeCase (fun _ => quick 209395027051423 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [43, 59] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 69742467939365 68221105941120 [59] := branch (takeCase (fun _ => quick 723027789435923 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [43, 59] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [43, 59] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 43, 59] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 108909911305 106333552512 [59] := branch (takeCase (fun _ => quick 368126196103 (by decide)) (takeCase (fun _ => quick 82088532911909 (by decide)) (takeCase (fun _ => quick 452822318069791 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4683126186115 4574759429664 [59] := branch (takeCase (fun _ => quick 12375400518805 (by decide)) (takeCase (fun _ => quick 6191720179976591 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 201374426002945 196717072147200 [59] := branch (takeCase (fun _ => quick 1111470950889151 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [43, 59] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2504927960015 2450102272464 [59] := branch (takeCase (fun _ => quick 13959570459665 (by decide)) (takeCase (fun _ => quick 4470053691006691 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 107711902280645 105410081858508 [59] := branch (takeCase (fun _ => quick 454831562516147 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [43, 59] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 57613343080345 56356782831360 [59] := branch (takeCase (fun _ => quick 501872550783511 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [43, 59] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4_1 : certified 1325106890847935 1296210435685968 [59] := branch (takeCase (fun _ => quick 882315572993729 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [43, 59] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [43, 59] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 43, 59] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2069288314795 2020338270720 [59] := branch (takeCase (fun _ => quick 8346702662461 (by decide)) (takeCase (fun _ => quick 1130215969112807 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 88979397536185 86920462419840 [59] := branch (takeCase (fun _ => quick 1002478372741687 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [43, 59] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 47593631240285 46551960987840 [59] := branch (takeCase (fun _ => quick 507687408052427 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [43, 59] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 1094653518526555 1070779283481600 [59] := branch (takeCase (fun _ => quick 1900768355351149 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [43, 59] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [43, 59] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 43, 59] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 39316477981105 38386427916672 [59] := branch (takeCase (fun _ => quick 223340590926703 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [43, 59] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 904278993565415 884487276579984 [59] := branch (takeCase (fun _ => quick 7524270968945321 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [43, 59] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [43, 59] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 43, 59] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 747013081640995 729342131189760 [59] := branch (takeCase (fun _ => quick 3278900395146421 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [43, 59] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [43, 59] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 43, 59] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [43, 59] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 43, 59] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [43, 59] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 43, 59] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 43, 59] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_61 : safe 12178728965 12063744000 1 61 48 :=
  scan_sound 12178728965 12063744000 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(4145910851,0),(42850902373,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(64058705791,0),(3,0),(315238741547,0),(7,0),(3,0),(115,0),(316189200163,0),(3,0),(11,0),(5,0),(3,0),(213517935293,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_157 : safe 12178728965 12063744000 1 157 28 :=
  scan_sound 12178728965 12063744000 1 157 [(77175102901,0),(3,0),(7,0),(357617654539,0),(3,0),(176200904471,0),(13,0),(3,0),(351924681509,0),(5,0),(3,0),(139317532283,0),(65,0),(3,0),(5,0),(11,0),(3,0),(164671518527,0),(449819658049,0),(3,0),(196692448781,0),(274445469943,0),(3,0),(7,0),(5,0),(3,0),(11,0),(192332234587,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 12178728965 12063744000 1 := block (n:=76) (join z_3_1_1_1_11_61 z_3_1_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_61 : safe 12178728965 12063744000 2 61 48 :=
  scan_sound 12178728965 12063744000 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(24232182708697,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12658107570433,0),(3,0),(41660945601337,0),(7,0),(3,0),(24373171730353,0),(65,0),(3,0),(11,0),(5,0),(3,0),(1502227531657,0),(35471124508657,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_157 : safe 12178728965 12063744000 2 157 28 :=
  scan_sound 12178728965 12063744000 2 157 [(9135404403193,0),(3,0),(7,0),(95,0),(3,0),(32898422660113,0),(13,0),(3,0),(38818908748633,0),(5,0),(3,0),(44081928029977,0),(49548659403337,0),(3,0),(5,0),(11,0),(3,0),(845,0),(14422767691393,0),(3,0),(95,0),(7739173643857,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 12178728965 12063744000 2 := block (n:=76) (join z_3_1_1_1_12_61 z_3_1_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_61 : safe 12178728965 12063744000 3 61 48 :=
  scan_sound 12178728965 12063744000 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(1716159337095899,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(721234551178879,0),(3,0),(5133658997012627,0),(7,0),(3,0),(115,0),(1988655862574203,0),(3,0),(11,0),(5,0),(3,0),(6946805041670693,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_157 : safe 12178728965 12063744000 3 157 28 :=
  scan_sound 12178728965 12063744000 3 157 [(7600561331022349,0),(3,0),(7,0),(8117852672212531,0),(3,0),(7470014417583239,0),(13,0),(3,0),(2994906622041821,0),(5,0),(3,0),(13010079308629763,0),(65,0),(3,0),(5,0),(11,0),(3,0),(10823450911647167,0),(2559424071652801,0),(3,0),(10531695792745109,0),(13012206581807143,0),(3,0),(7,0),(5,0),(3,0),(11,0),(14416037365392547,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 12178728965 12063744000 3 := block (n:=76) (join z_3_1_1_1_13_61 z_3_1_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_61 : safe 12178728965 12063744000 4 61 31 :=
  scan_sound 12178728965 12063744000 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(73301169833771857,0),(331957830158090737,0),(3,0),(236146650906755137,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 12178728965 12063744000 4 := block (n:=31) z_3_1_1_1_14_61 (by decide)
private lemma b_3_1_1_1_15 : barrier 12178728965 12063744000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 12178728965 12063744000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 12178728965 12063744000 [] := by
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

private lemma row_3_1_1_1 : certified 206419135 201062400 [59] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 122593341683 (by decide)) (takeCase (fun _ => quick 1799042723497 (by decide)) (takeCase (fun _ => quick 380476950114923 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 8876022805 8650252800 [59] := branch (takeCase (fun _ => quick 54186004099 (by decide)) (takeCase (fun _ => quick 5817758910041 (by decide)) (takeCase (fun _ => quick 90652150099579 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 381668980615 371965440000 [59] := branch (takeCase (fun _ => quick 2609769328393 (by decide)) (takeCase (fun _ => quick 109260851961227 (by decide)) (takeCase (fun _ => quick 4954663758131953 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 16411766166445 15994518489600 [59] := branch (takeCase (fun _ => quick 164017168791451 (by decide)) (takeCase (fun _ => quick 5084048710685729 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 705705945157135 687764299622400 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [43, 59] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4747640105 4632812800 [59] := branch (takeCase (fun _ => quick 31985025959 (by decide)) (takeCase (fun _ => quick 2012753319301 (by decide)) (takeCase (fun _ => quick 14460693522239 (by decide)) (takeCase (fun _ => quick 5860423809135821 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 204148524515 199316241600 [59] := branch (takeCase (fun _ => quick 2084246103413 (by decide)) (takeCase (fun _ => quick 80147618011087 (by decide)) (takeCase (fun _ => quick 3321744730976573 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 8778386554145 8570703680000 [59] := branch (takeCase (fun _ => quick 18396378228191 (by decide)) (takeCase (fun _ => quick 1484612414232749 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 377470621828235 368540363531200 [59] := branch (takeCase (fun _ => quick 272779270948637 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [43, 59] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 109195722415 106563072000 [59] := branch (takeCase (fun _ => quick 1099720238833 (by decide)) (takeCase (fun _ => quick 65193336622787 (by decide)) (takeCase (fun _ => quick 2729691804519193 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4695416063845 4584633984000 [59] := branch (takeCase (fun _ => quick 45607309384531 (by decide)) (takeCase (fun _ => quick 2643293869092809 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 201902890745335 197141683200000 [59] := branch (takeCase (fun _ => quick 430120736138617 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [43, 59] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2511501615545 2450959033600 [59] := branch (takeCase (fun _ => quick 5415183433271 (by decide)) (takeCase (fun _ => quick 1473367412034869 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 107994569468435 105446942059200 [59] := branch (takeCase (fun _ => quick 46295162805797 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [43, 59] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 57764537157535 56372066150400 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [43, 59] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6_1 : certified 1328584354623305 1296557529836800 [59] := branch (takeCase (fun _ => quick 7886677217248199 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [43, 59] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [43, 59] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 43, 59] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_61 : safe 231395850335 229814323200 1 61 48 :=
  scan_sound 231395850335 229814323200 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(5376111729647,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_157 : safe 231395850335 229814323200 1 157 48 :=
  scan_sound 231395850335 229814323200 1 157 [(5964046631959,0),(3,0),(7,0),(3139572869161,0),(3,0),(3061070798189,0),(13,0),(3,0),(5114895449831,0),(5,0),(3,0),(6408609041657,0),(65,0),(3,0),(5,0),(11,0),(3,0),(3190447655333,0),(2537720872411,0),(3,0),(1190834029919,0),(41111721997,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1628086697113,0),(3,0),(5,0),(7,0),(3,0),(13,0),(7013149215301,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(4303585053077,0),(1506284430283,0),(3,0),(5,0),(13,0),(3,0),(9343096105313,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_253 : safe 231395850335 229814323200 1 253 20 :=
  scan_sound 231395850335 229814323200 1 253 [(11,0),(3,0),(215,0),(7,0),(3,0),(11099943830861,0),(5,0),(3,0),(1665597945287,0),(3277100787253,0),(3,0),(5,0),(3380344119919,0),(3,0),(6882325036883,0),(6400044122881,0),(3,0),(7,0),(17,0),(3,0)] (by decide)
private lemma b_3_2_1_1_11 : barrier 231395850335 229814323200 1 := block (n:=116) (join z_3_2_1_1_11_61 (join z_3_2_1_1_11_157 z_3_2_1_1_11_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_61 : safe 231395850335 229814323200 2 61 48 :=
  scan_sound 231395850335 229814323200 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(972048562998643,0),(750368932837483,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_157 : safe 231395850335 229814323200 2 157 48 :=
  scan_sound 231395850335 229814323200 2 157 [(4418512039747,0),(3,0),(7,0),(95,0),(3,0),(207843413022667,0),(13,0),(3,0),(499756427926627,0),(5,0),(3,0),(599699688126883,0),(650395771484083,0),(3,0),(5,0),(11,0),(3,0),(845,0),(1104340273310107,0),(3,0),(95,0),(844206146632843,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1712511531515227,0),(3,0),(1806037006371907,0),(850135975570963,0),(3,0),(2031731726462827,0),(5,0),(3,0),(95,0),(2300579411015803,0),(3,0),(5,0),(13,0),(3,0),(215,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_253 : safe 231395850335 229814323200 2 253 20 :=
  scan_sound 231395850335 229814323200 2 253 [(11,0),(3,0),(2612472187479067,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(1493417137945723,0),(3,0),(5,0),(95,0),(3,0),(2645334891451723,0),(2979005802674707,0),(3,0),(7,0),(17,0),(3,0)] (by decide)
private lemma b_3_2_1_1_12 : barrier 231395850335 229814323200 2 := block (n:=116) (join z_3_2_1_1_12_61 (join z_3_2_1_1_12_157 z_3_2_1_1_12_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_13_61 : safe 231395850335 229814323200 3 61 48 :=
  scan_sound 231395850335 229814323200 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(83508561465910247,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_13_157 : safe 231395850335 229814323200 3 157 19 :=
  scan_sound 231395850335 229814323200 3 157 [(20999095285535071,0),(3,0),(7,0),(105313297756753249,0),(3,0),(114722234276177981,0),(13,0),(3,0),(170481696816628559,0),(5,0),(3,0),(110142498907364177,0),(65,0),(3,0),(5,0),(11,0),(3,0),(166947727398973733,0),(302002239234962779,0)] (by decide)
private lemma b_3_2_1_1_13 : barrier 231395850335 229814323200 3 := block (n:=67) (join z_3_2_1_1_13_61 z_3_2_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_14_61 : safe 231395850335 229814323200 4 61 4 :=
  scan_sound 231395850335 229814323200 4 61 [(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_3_2_1_1_14 : barrier 231395850335 229814323200 4 := block (n:=4) z_3_2_1_1_14_61 (by decide)
private lemma b_3_2_1_1_15 : barrier 231395850335 229814323200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_2_1_1_16 : barrier 231395850335 229814323200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_2_1_1_1 : certified 231395850335 229814323200 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_3_2_1_1_11
  · exact b_3_2_1_1_12
  · exact b_3_2_1_1_13
  · exact b_3_2_1_1_14
  · exact b_3_2_1_1_15
  · exact b_3_2_1_1_16

private lemma row_3_2_1_1 : certified 3921963565 3830238720 [59] := branch (takeCase row_3_2_1_1_1 (takeCase (fun _ => quick 1842939416993 (by decide)) (takeCase (fun _ => quick 154964015953363 (by decide)) (takeCase (fun _ => quick 8858609691569993 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 168644433295 164787315840 [59] := branch (takeCase (fun _ => quick 1460191853521 (by decide)) (takeCase (fun _ => quick 47799664182371 (by decide)) (takeCase (fun _ => quick 5902936567724281 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 7251710631685 7085941632000 [59] := branch (takeCase (fun _ => quick 62204684226547 (by decide)) (takeCase (fun _ => quick 2641396269470633 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 311823557162455 304695577226880 [59] := branch (takeCase (fun _ => quick 1643103908852569 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [43, 59] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 90205161995 88255083840 [59] := branch (takeCase (fun _ => quick 1012758241181 (by decide)) (takeCase (fun _ => quick 5338199025031 (by decide)) (takeCase (fun _ => quick 2316049274422181 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3878821965785 3796974402480 [59] := branch (takeCase (fun _ => quick 34092067323287 (by decide)) (takeCase (fun _ => quick 2435069107523029 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 166789344528755 163271905104000 [59] := branch (takeCase (fun _ => quick 146579975059589 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [43, 59] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 2074718725885 2030026521600 [59] := branch (takeCase (fun _ => quick 7501591020907 (by decide)) (takeCase (fun _ => quick 1339015654678673 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 89212905213055 87337277395200 [59] := branch (takeCase (fun _ => quick 467282270682049 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [43, 59] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 47718530695355 46690769590080 [59] := branch (takeCase (fun _ => quick 148193937439949 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [43, 59] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 1097526205993165 1073887860165120 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [43, 59] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [43, 59] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 43, 59] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 74517307735 72784588800 [59] := branch (takeCase (fun _ => quick 79599736537 (by decide)) (takeCase (fun _ => quick 38048691079163 (by decide)) (takeCase (fun _ => quick 2003328397728577 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 3204244232605 3131391513600 [59] := branch (takeCase (fun _ => quick 8090173230859 (by decide)) (takeCase (fun _ => quick 656816459198321 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 137782502002015 134651489280000 [59] := branch (takeCase (fun _ => quick 975207879191713 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [43, 59] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1713898077905 1677078233600 [59] := branch (takeCase (fun _ => quick 7905335563919 (by decide)) (takeCase (fun _ => quick 1019501934197181 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 73697617349915 72152479459200 [59] := branch (takeCase (fun _ => quick 328330970847533 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [43, 59] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 39419655791815 38575832064000 [59] := branch (takeCase (fun _ => quick 233168951623753 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [43, 59] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 906652083211745 887247170163200 [59] := branch (takeCase (fun _ => quick 9219097119268511 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [43, 59] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [43, 59] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 43, 59] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1415828846965 1382917240320 [59] := branch (takeCase (fun _ => quick 9844794968803 (by decide)) (takeCase (fun _ => quick 517213833884537 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 60880640419495 59496871271040 [59] := branch (takeCase (fun _ => quick 125630012894761 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [43, 59] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 32564063480195 31864718079040 [59] := branch (takeCase (fun _ => quick 51595972455701 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 1400254729648385 1370907075536880 [59] := branch (takeCase (fun _ => quick 4369428341179967 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [43, 59] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 748973460044485 732946137369600 [59] := branch (takeCase (fun _ => quick 6927351701143987 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [43, 59] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [43, 59] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 43, 59] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 26900748092335 26275437619200 [59] := branch (takeCase (fun _ => quick 59973249068017 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 1156732167970405 1130440986662400 [59] := branch (takeCase (fun _ => quick 4665812634907219 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [43, 59] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 618717206123705 605429875142400 [59] := branch (takeCase (fun _ => quick 7033000711201079 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [43, 59] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [43, 59] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 43, 59] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 511114213754365 499233324817920 [59] := branch (takeCase (fun _ => quick 3443785921074283 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [43, 59] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [43, 59] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 43, 59] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [43, 59] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 43, 59] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [43, 59] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 43, 59] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [43, 59] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 43, 59] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 43, 59] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2683448755 2613895680 [59] := branch (takeCase (fun _ => quick 11218284229 (by decide)) (takeCase (fun _ => quick 1300598810879 (by decide)) (takeCase (fun _ => quick 75129474418189 (by decide)) (takeCase (fun _ => quick 4730541918864983 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 115388296465 112456920960 [59] := branch (takeCase (fun _ => quick 841741882063 (by decide)) (takeCase (fun _ => quick 23219657149181 (by decide)) (takeCase (fun _ => quick 1174639369012903 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4961696747995 4835707008000 [59] := branch (takeCase (fun _ => quick 6439960801261 (by decide)) (takeCase (fun _ => quick 72677541452279 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 213352960163785 207935460750720 [59] := branch (takeCase (fun _ => quick 358991599041607 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [43, 59] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 61719321365 60228512960 [59] := branch (takeCase (fun _ => quick 223009827203 (by decide)) (takeCase (fun _ => quick 5677101583961 (by decide)) (takeCase (fun _ => quick 612676956581243 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2653930818695 2591194887120 [59] := branch (takeCase (fun _ => quick 17120270596361 (by decide)) (takeCase (fun _ => quick 1641605717848603 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 114119025203885 111422748976000 [59] := branch (takeCase (fun _ => quick 566057718231707 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [43, 59] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1419544391395 1385364710400 [59] := branch (takeCase (fun _ => quick 14531364001141 (by decide)) (takeCase (fun _ => quick 788345056914959 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 61040408829985 59602168108800 [59] := branch (takeCase (fun _ => quick 177125705969887 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [43, 59] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 32649521002085 31863497251520 [59] := branch (takeCase (fun _ => quick 309916117922387 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 1403929403089655 1370854552207440 [59] := branch (takeCase (fun _ => quick 9151761604015289 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [43, 59] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 750938983047955 732860545697280 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [43, 59] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [43, 59] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 43, 59] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 50985526345 49794712704 [59] := branch (takeCase (fun _ => quick 34268418247 (by decide)) (takeCase (fun _ => quick 77500565286245 (by decide)) (takeCase (fun _ => quick 859024119316831 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2192377632835 2142304344288 [59] := branch (takeCase (fun _ => quick 23489794588885 (by decide)) (takeCase (fun _ => quick 3679424585873519 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 94272238211905 92120218502400 [59] := branch (takeCase (fun _ => quick 766620348446719 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [43, 59] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1172667105935 1147353171888 [59] := branch (takeCase (fun _ => quick 1173830667281 (by decide)) (takeCase (fun _ => quick 2611162354684963 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 50424685555205 49362262599636 [59] := branch (takeCase (fun _ => quick 136079612774195 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [43, 59] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 26971343436505 26391197733120 [59] := branch (takeCase (fun _ => quick 214388046975319 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 1159767767769715 1135421302472640 [59] := branch (takeCase (fun _ => quick 749016681369733 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [43, 59] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 620340899039615 606999622641456 [59] := branch (takeCase (fun _ => quick 4272603796962113 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [43, 59] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [43, 59] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 43, 59] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 968725000555 946230236160 [59] := branch (takeCase (fun _ => quick 4359140184829 (by decide)) (takeCase (fun _ => quick 132661588958759 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 41655175023865 40709405387520 [59] := branch (takeCase (fun _ => quick 12110297356663 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [43, 59] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 22280675012765 21802721691520 [59] := branch (takeCase (fun _ => quick 17694787203083 (by decide)) (takeCase (fun _ => quick 3062584557635441 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 958069025548895 938012549137440 [59] := branch (takeCase (fun _ => quick 5333458640432801 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [43, 59] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 512455525293595 501502025164800 [59] := branch (takeCase (fun _ => quick 3535782649755181 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [43, 59] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [43, 59] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 43, 59] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 18405775010545 17978505181824 [59] := branch (takeCase (fun _ => quick 69837360330415 (by decide)) (takeCase (fun _ => quick 42996321745765277 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 791448325453435 773484325208928 [59] := branch (takeCase (fun _ => quick 7216554093176077 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [43, 59] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 423332825242535 414254723564528 [59] := branch (takeCase (fun _ => quick 45246810441257 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [43, 59] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [43, 59] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 43, 59] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 349709725200355 341591729149440 [59] := branch (takeCase (fun _ => quick 1486456290821749 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [43, 59] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [43, 59] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 43, 59] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [43, 59] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [43, 59] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 43, 59] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [43, 59] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [43, 59] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 43, 59] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [43, 59] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 43, 59] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 43, 59] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 34884833815 33980728320 [59] := branch (takeCase (fun _ => quick 122728672153 (by decide)) (takeCase (fun _ => quick 9687278851643 (by decide)) (takeCase (fun _ => quick 852258138373633 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1500047854045 1461943607040 [59] := branch (takeCase (fun _ => quick 6411633884491 (by decide)) (takeCase (fun _ => quick 838867842918449 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 64502057723935 62864347392000 [59] := branch (takeCase (fun _ => quick 631800127584097 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [43, 59] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 802351177745 782972615040 [59] := branch (takeCase (fun _ => quick 504704993231 (by decide)) (takeCase (fun _ => quick 45020190181117 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 34501100643035 33685617278880 [59] := branch (takeCase (fun _ => quick 182417871298157 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 1483547327650505 1448499337824000 [59] := branch (takeCase (fun _ => quick 7673687476378439 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [43, 59] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 18454077088135 18009786009600 [59] := branch (takeCase (fun _ => quick 131592368904457 (by decide)) (takeCase (fun _ => quick 408579991608203 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 793525314789805 774830111731200 [59] := branch (takeCase (fun _ => quick 5540783918169499 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [43, 59] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 424443773027105 414226494084480 [59] := branch (takeCase (fun _ => quick 311180822615519 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [43, 59] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [43, 59] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 43, 59] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 662811842485 647332874496 [59] := branch (takeCase (fun _ => quick 6493201594147 (by decide)) (takeCase (fun _ => quick 472630137415481 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 28500909226855 27850025714112 [59] := branch (takeCase (fun _ => quick 71064747235561 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 1225539096754765 1197565817817600 [59] := branch (takeCase (fun _ => quick 1375241022619963 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [43, 59] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 15244672377155 14915628316512 [59] := branch (takeCase (fun _ => quick 106444904530133 (by decide)) (takeCase (fun _ => quick 23291420134489519 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 655520912217665 641711009162664 [59] := branch (takeCase (fun _ => quick 2057331885705503 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [43, 59] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 350627464674565 343086423482880 [59] := branch (takeCase (fun _ => quick 650159639737843 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [43, 59] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [43, 59] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 43, 59] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 12593425007215 12301023651840 [59] := branch (takeCase (fun _ => quick 96537612407473 (by decide)) (takeCase (fun _ => quick 3298685854879235 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 541517275310245 529223585748480 [59] := branch (takeCase (fun _ => quick 5267291234881171 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [43, 59] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 289648775165945 283436086644480 [59] := branch (takeCase (fun _ => quick 2106870091287671 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [43, 59] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [43, 59] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [43, 59] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 43, 59] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 239275075137085 233721148421376 [59] := branch (takeCase (fun _ => quick 1965209163245227 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [43, 59] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [43, 59] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [43, 59] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 43, 59] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [43, 59] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [43, 59] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 43, 59] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [43, 59] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 43, 59] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [43, 59] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 43, 59] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 43, 59] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 453502839595 441749552640 [59] := branch (takeCase (fun _ => quick 2278328423101 (by decide)) (takeCase (fun _ => quick 170494044810599 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 19500622102585 19005270526080 [59] := branch (takeCase (fun _ => quick 68598879553207 (by decide)) (takeCase (fun _ => quick 10640764105894325 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 838526750411155 817236672384000 [59] := branch (takeCase (fun _ => quick 2272149732162469 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [43, 59] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 10430565310685 10178645942080 [59] := branch (takeCase (fun _ => quick 5313623128907 (by decide)) (takeCase (fun _ => quick 4057988411613041 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 448514308359455 437913108371760 [59] := branch (takeCase (fun _ => quick 3813952458514529 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [43, 59] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 239903002145755 234127262899200 [59] := branch (takeCase (fun _ => quick 974836175978989 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [43, 59] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [43, 59] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [43, 59] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 43, 59] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 8616553952305 8415328977792 [59] := branch (takeCase (fun _ => quick 42304669301743 (by decide)) (takeCase (fun _ => quick 1124520028564829 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 370511819949115 362050403521824 [59] := branch (takeCase (fun _ => quick 3824870175962317 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [43, 59] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 198180740903015 193903205196624 [59] := branch (takeCase (fun _ => quick 528712104231401 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [43, 59] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [43, 59] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [43, 59] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 43, 59] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 163714525093795 159913338055680 [59] := branch (takeCase (fun _ => quick 1909524430020661 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [43, 59] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [43, 59] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 43, 59] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [43, 59] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 43, 59] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [43, 59] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 43, 59] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [43, 59] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 43, 59] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 43, 59] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5895536914735 5742744268800 [59] := branch (takeCase (fun _ => quick 36448189524337 (by decide)) (takeCase (fun _ => quick 616493021625923 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 253508087333605 247068520473600 [59] := branch (takeCase (fun _ => quick 1355431095464659 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [43, 59] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 135597349038905 132322399193600 [59] := branch (takeCase (fun _ => quick 898950917025719 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [43, 59] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [43, 59] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 43, 59] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 112015201379965 109399278320640 [59] := branch (takeCase (fun _ => quick 1022373757360363 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [43, 59] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [43, 59] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 43, 59] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [43, 59] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 43, 59] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [43, 59] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 43, 59] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [43, 59] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 43, 59] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 43, 59] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 76641979891555 74655675578880 [59] := branch (takeCase (fun _ => quick 546674356646389 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [43, 59] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [43, 59] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 43, 59] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1456197617939545 1422190619777664 [59] := branch (takeCase (fun _ => quick 4915968612718807 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [43, 59] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [43, 59] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 43, 59] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [43, 59] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 43, 59] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [43, 59] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 43, 59] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 43, 59] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 996345738590215 970523782609920 [59] := branch (takeCase (fun _ => quick 4983767230666633 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [43, 59] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [43, 59] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 43, 59] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [43, 59] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 43, 59] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [43, 59] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 43, 59] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 43, 59] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [43, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [43, 59] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 43, 59] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [43, 59] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 43, 59] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 43, 59] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [43, 59] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 43, 59] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [43, 59] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 43, 59] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 43, 59] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [43, 59] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 43, 59] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 43, 59] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 43, 59] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 43, 59] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 43, 59] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 43, 59] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43, 57, 59, 65, 69, 95, 115, 129, 177, 195, 215, 247, 285, 295, 299, 345, 437, 559, 645, 741, 767, 817, 885, 897, 989, 1121, 1235, 1311, 1357, 1495, 1677, 2185, 2301, 2451, 2537, 2795, 2967, 3363, 3705, 3835, 4071, 4085, 4485, 4945, 5605, 5681, 6555, 6785, 7611, 8385, 10621, 11505, 12255, 12685, 12857, 14573, 14835, 16815, 17043, 17641, 18791, 20355, 25783, 28405, 31863, 32981, 38055, 38571, 43719, 48203, 52923, 53105, 56373, 58351, 64285, 72865, 77349, 85215, 88205, 93955, 98943, 128915, 144609, 159315, 164905, 175053, 192855, 218595, 241015, 244283, 264615, 281865, 291755, 335179, 386745, 494715, 626639, 723045, 732849, 758563, 875265, 1005537, 1108669, 1221415, 1675895, 1879917, 2275689, 3133195, 3326007, 3664245, 3792815, 5027685, 5543345, 9399585, 11378445, 14412697, 16630035, 43238091, 72063485]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 216190455 39 31 209588745 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*43^g*59^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*43^g*59^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 59 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 216190455 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 59))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 61^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 61^8 ≤ m := by
      rw [show 61^8=61^7*61 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 216190455*61^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 61 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 61) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*43^g*59^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (59^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 43),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 216190455 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*59^(h-1)*m
  have en : 3*N*m = 216190455*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 59) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (43238091*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 216190455*M = 43238091*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (43238091*M) := (show Odd 43238091 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 43 by decide).pow).mul (show Odd 59 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (59, 1, false)] 61 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*43^e5*59^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := caseK
