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

private def limit (N D : ℕ) := max 63 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*63*(3000000*63) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*63+1) ≤ N*u*(3000000*63) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*63+1) ≤ N*u^2*(3000000*63))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 63 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*63^3*(3000000*63)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*63 ≤ q := by omega
  have pp : 63 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*63 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 63^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<63) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 63^3 ≤ p^a*q^(b-1) := by
      have l : 63^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 63^3=63*63^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 63 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*63+1) ≤ N*p^a*(3000000*63) := by
    have t : D*(u+1)*(3000000*63+1) ≤ N*u*(3000000*63) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*63+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*63 ≤ q-3000000*63 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    63 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 63 n)
    (cap : 10^21 ≤ 3*(N*(63+2*n)^a)*(63+2*n) ∨
      D*(63+2*n)^2 ≤ N*(62+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 63+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (62+2*n) (by omega)
      rw [show 62+2*n+1 = 63+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (62+2*n)^2*x) eq
      have pos : 0 < (62+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-31) (by omega)
  rw [show 63+2*(k-31)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*63^2≤N*62^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*63^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*63^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*63^2) :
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
private lemma z_1_1_1_1_11_63 : safe 74506315 73328640 1 63 32 :=
  scan_sound 74506315 73328640 1 63 [(3,0),(5,0),(12743141,66),(3,0),(177272857,59),(321484151,56),(3,0),(7,0),(478625633,48),(3,0),(158004085,43),(5,0),(3,0),(378708103,38),(7,0),(3,0),(5,0),(196583759,32),(3,0),(847739587,30),(65,0),(3,0),(9075853,26),(656354123,25),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 74506315 73328640 1 := block (n:=32) z_1_1_1_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_63 : safe 74506315 73328640 2 63 32 :=
  scan_sound 74506315 73328640 2 63 [(3,0),(5,0),(5635550903,0),(3,0),(38618184863,0),(53508394943,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(36418104287,0),(7,0),(3,0),(5,0),(6474450863,0),(3,0),(95487219719,0),(59943698015,0),(3,0),(65,0),(165429782423,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 74506315 73328640 2 := block (n:=32) z_1_1_1_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_63 : safe 74506315 73328640 3 63 32 :=
  scan_sound 74506315 73328640 3 63 [(3,0),(5,0),(3588075262589,0),(3,0),(830246325481,0),(65,0),(3,0),(7,0),(6263735748353,0),(3,0),(65,0),(5,0),(3,0),(9911214860023,0),(7,0),(3,0),(5,0),(13347131861519,0),(3,0),(511130374651,0),(65,0),(3,0),(8127381302389,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 74506315 73328640 3 := block (n:=32) z_1_1_1_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_63 : safe 74506315 73328640 4 63 32 :=
  scan_sound 74506315 73328640 4 63 [(3,0),(5,0),(84836969881151,0),(3,0),(68361947308367,0),(316399431645071,0),(3,0),(7,0),(368705989449647,0),(3,0),(41522140235519,0),(5,0),(3,0),(901326795706319,0),(7,0),(3,0),(5,0),(901310080993391,0),(3,0),(404787617073887,0),(642024116317391,0),(3,0),(1370573386301087,0),(287052026691071,0),(3,0),(2047899408306863,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 74506315 73328640 4 := block (n:=32) z_1_1_1_1_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_63 : safe 74506315 73328640 5 63 32 :=
  scan_sound 74506315 73328640 5 63 [(3,0),(5,0),(12623745882898517,0),(3,0),(20216578923442873,0),(18669578844649751,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(25857685075706983,0),(7,0),(3,0),(5,0),(67972496121311951,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(305,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 74506315 73328640 5 := block (n:=32) z_1_1_1_1_15_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_63 : safe 74506315 73328640 6 63 1 :=
  scan_sound 74506315 73328640 6 63 [(3,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 74506315 73328640 6 := block (n:=1) z_1_1_1_1_16_63 (by decide)
private lemma row_1_1_1_1_1 : certified 74506315 73328640 [] := by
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

private lemma row_1_1_1_1 : certified 1221415 1182720 [61] := branch (takeCase row_1_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 43276108727 (by decide)) (takeCase (fun _ => quick 2447656903427 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 11316061090805291 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_63 : safe 3203771545 3154798080 1 63 34 :=
  scan_sound 3203771545 3154798080 1 63 [(3,0),(5,0),(16623914543,0),(3,0),(188854987,0),(18507439589,0),(3,0),(7,0),(17996336291,0),(3,0),(49148343007,0),(5,0),(3,0),(30649404181,0),(7,0),(3,0),(5,0),(14825933165,0),(3,0),(3168862153,0),(65,0),(3,0),(60414390823,0),(50727134561,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9366278963,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 3203771545 3154798080 1 := block (n:=34) z_1_1_1_2_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_63 : safe 3203771545 3154798080 2 63 34 :=
  scan_sound 3203771545 3154798080 2 63 [(3,0),(5,0),(1696851439013,0),(3,0),(902194930013,0),(289302176957,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(722722241309,0),(7,0),(3,0),(5,0),(273846213773,0),(3,0),(5652854798741,0),(2053092885149,0),(3,0),(65,0),(1438306579013,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7977196811597,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 3203771545 3154798080 2 := block (n:=34) z_1_1_1_2_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_63 : safe 3203771545 3154798080 3 63 34 :=
  scan_sound 3203771545 3154798080 3 63 [(3,0),(5,0),(108434340027383,0),(3,0),(167722848201019,0),(65,0),(3,0),(7,0),(187660766073731,0),(3,0),(65,0),(5,0),(3,0),(262297430243941,0),(7,0),(3,0),(5,0),(334804422916013,0),(3,0),(422187755349361,0),(65,0),(3,0),(127397290272223,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(731777284408883,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 3203771545 3154798080 3 := block (n:=34) z_1_1_1_2_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_63 : safe 3203771545 3154798080 4 63 34 :=
  scan_sound 3203771545 3154798080 4 63 [(3,0),(5,0),(9185217157107773,0),(3,0),(3823793868686189,0),(6627237666607661,0),(3,0),(7,0),(3765816881839757,0),(3,0),(27195288158115965,0),(5,0),(3,0),(14205492469757165,0),(7,0),(3,0),(5,0),(49127363199823565,0),(3,0),(51561823366748189,0),(23470271743905773,0),(3,0),(27625728390839645,0),(1112090506757501,0),(3,0),(51787565543846285,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(93490134022605389,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 3203771545 3154798080 4 := block (n:=34) z_1_1_1_2_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_63 : safe 3203771545 3154798080 5 63 3 :=
  scan_sound 3203771545 3154798080 5 63 [(3,0),(5,0),(11268150115080575,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 3203771545 3154798080 5 := block (n:=3) z_1_1_1_2_15_63 (by decide)
private lemma b_1_1_1_2_16 : barrier 3203771545 3154798080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 3203771545 3154798080 [] := by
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

private lemma row_1_1_1_2 : certified 52520845 50883840 [61] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 927811659941 (by decide)) (takeCase (fun _ => quick 5260955388809 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 2258396335 2188032000 [61] := branch (takeCase (fun _ => quick 7720472423 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 45032160215663 (by decide)) (takeCase (fun _ => quick 5181130672249883 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 97111042405 94085402880 [61] := branch (takeCase (fun _ => quick 1144221229493 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1299397882200269 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 4175774823415 4045672350720 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 179558317406845 173963911107840 [61] := branch (takeCase (fun _ => quick 2125461409174109 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [43, 61] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_63 : safe 1713645245 1689614080 1 63 40 :=
  scan_sound 1713645245 1689614080 1 63 [(3,0),(5,0),(0,0),(3,0),(20531437391,0),(21996469153,0),(3,0),(7,0),(395,0),(3,0),(15120221267,0),(5,0),(3,0),(18497674001,0),(7,0),(3,0),(5,0),(28545078153,0),(3,0),(2207545397,0),(65,0),(3,0),(9644386043,0),(24218220781,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11456918679,0),(3,0),(17597270819,0),(7,0),(3,0),(115,0),(22710848731,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1713645245 1689614080 1 := block (n:=40) z_1_1_2_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_63 : safe 1713645245 1689614080 2 63 40 :=
  scan_sound 1713645245 1689614080 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(1301730038425,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(447268333945,0),(7,0),(3,0),(5,0),(1507963050793,0),(3,0),(1842273330833,0),(597476072185,0),(3,0),(65,0),(1618894175617,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4426911031273,0),(3,0),(1022363746529,0),(7,0),(3,0),(436874225177,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1713645245 1689614080 2 := block (n:=40) z_1_1_2_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_63 : safe 1713645245 1689614080 3 63 40 :=
  scan_sound 1713645245 1689614080 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(45135695879201,0),(7,0),(3,0),(5,0),(14423261514953,0),(3,0),(12048724183997,0),(65,0),(3,0),(7745608661843,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(205897139063703,0),(3,0),(177036054175691,0),(7,0),(3,0),(115,0),(504810286462451,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1713645245 1689614080 3 := block (n:=40) z_1_1_2_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_63 : safe 1713645245 1689614080 4 63 40 :=
  scan_sound 1713645245 1689614080 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(3148617622538569,0),(3,0),(7,0),(395,0),(3,0),(1580546199747161,0),(5,0),(3,0),(20391377544032521,0),(7,0),(3,0),(5,0),(30148048114789993,0),(3,0),(15219207615792249,0),(34227989002455561,0),(3,0),(28576700316119737,0),(14596333971715929,0),(3,0),(41932940129615657,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(28842844315911657,0),(3,0),(305,0),(7,0),(3,0),(15571957838848585,0),(102753605941893945,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1713645245 1689614080 4 := block (n:=40) z_1_1_2_1_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_63 : safe 1713645245 1689614080 5 63 7 :=
  scan_sound 1713645245 1689614080 5 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(500662956102158593,0),(3,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1713645245 1689614080 5 := block (n:=7) z_1_1_2_1_15_63 (by decide)
private lemma b_1_1_2_1_16 : barrier 1713645245 1689614080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1713645245 1689614080 [] := by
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

private lemma row_1_1_2_1 : certified 28092545 27251840 [61] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 977010128737 (by decide)) (takeCase (fun _ => quick 61175716697589 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 1207979435 1172448480 [61] := branch (takeCase (fun _ => quick 660714043 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2184559876771 (by decide)) (takeCase (fun _ => quick 1468845274883263 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 51943115705 50415904000 [61] := branch (takeCase (fun _ => quick 267228010801 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1572146296159081 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 2233553975315 2167884491360 [61] := branch (takeCase (fun _ => quick 24401641771923 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 96042820938545 93219033747840 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [43, 61] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_63 : safe 39413840635 38864179200 1 63 40 :=
  scan_sound 39413840635 38864179200 1 63 [(3,0),(5,0),(0,0),(3,0),(471886351753,0),(93528196871,0),(3,0),(7,0),(85637666897,0),(3,0),(281169418021,0),(5,0),(3,0),(305707122967,0),(7,0),(3,0),(5,0),(444765437279,0),(3,0),(83760929683,0),(65,0),(3,0),(705394808509,0),(822949854107,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(880741072769,0),(3,0),(132576517333,0),(7,0),(3,0),(115,0),(670498634717,0),(3,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 39413840635 38864179200 1 := block (n:=40) z_1_1_3_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_63 : safe 39413840635 38864179200 2 63 40 :=
  scan_sound 39413840635 38864179200 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(7181784366287,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(52425099185903,0),(7,0),(3,0),(5,0),(12739535345087,0),(3,0),(58738764501143,0),(5020037478767,0),(3,0),(65,0),(60731724687143,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(36142175551487,0),(3,0),(118737843637703,0),(7,0),(3,0),(45779043459407,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 39413840635 38864179200 2 := block (n:=40) z_1_1_3_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_63 : safe 39413840635 38864179200 3 63 40 :=
  scan_sound 39413840635 38864179200 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(7,0),(3561007993144817,0),(3,0),(65,0),(5,0),(3,0),(5433062005461127,0),(7,0),(3,0),(5,0),(407854878476831,0),(3,0),(4628072666015563,0),(65,0),(3,0),(6081591144751141,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(694627970220161,0),(3,0),(15932168822014573,0),(7,0),(3,0),(115,0),(14107077864339077,0),(3,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 39413840635 38864179200 3 := block (n:=40) z_1_1_3_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_63 : safe 39413840635 38864179200 4 63 17 :=
  scan_sound 39413840635 38864179200 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(129180264710799263,0),(3,0),(7,0),(36075610288342463,0),(3,0),(175107308104030223,0),(5,0),(3,0),(400485433991023583,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 39413840635 38864179200 4 := block (n:=17) z_1_1_3_1_14_63 (by decide)
private lemma b_1_1_3_1_15 : barrier 39413840635 38864179200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 39413840635 38864179200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 39413840635 38864179200 [] := by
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

private lemma row_1_1_3_1 : certified 646128535 626841600 [61] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 16961419022663 (by decide)) (takeCase (fun _ => quick 619795098272723 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 27783527005 26968435200 [61] := branch (takeCase (fun _ => quick 271638552701 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 259545629829461 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1194691661215 1159656960000 [61] := branch (takeCase (fun _ => quick 3247651344887 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 51371741432245 49865263526400 [61] := branch (takeCase (fun _ => quick 396156773085029 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [43, 61] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 14860956305 14417406080 [61] := branch (takeCase (fun _ => quick 60966422873 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 625670854399057 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 639021121115 620276129760 [61] := branch (takeCase (fun _ => quick 4210870620235 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 27477908207945 26672201248000 [61] := branch (takeCase (fun _ => quick 23328297390369 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 1181550052941635 1146904981332320 [61] := branch (takeCase (fun _ => quick 1819479869506403 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [43, 61] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 341801995015 331600389120 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 14697485785645 14266353104640 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 631991888782735 613460719872000 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [43, 61] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7861445885345 7626808999040 [61] := branch (takeCase (fun _ => quick 33335958082761 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 338042173069835 328126123526880 [61] := branch (takeCase (fun _ => quick 1777657283429851 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [43, 61] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 180813255362935 175416607027200 [61] := branch (takeCase (fun _ => quick 1997781350851103 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [43, 61] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [43, 61] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [43, 61] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 43, 61] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_63 : safe 1415619985 1396910592 1 63 44 :=
  scan_sound 1415619985 1396910592 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(707533115,0),(3,0),(66580686679,0),(5,0),(3,0),(23198343229,1),(7,0),(3,0),(5,0),(58180798805,0),(3,0),(102514059409,0),(13,0),(3,0),(96138955999,0),(28066540265,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(25933627879,0),(7,0),(3,0),(23,0),(6271157567,0),(3,0),(11,0),(5,0),(3,0),(26569552417,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1415619985 1396910592 1 := block (n:=44) z_1_2_1_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_63 : safe 1415619985 1396910592 2 63 44 :=
  scan_sound 1415619985 1396910592 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(43,0),(3,0),(19,0),(5,0),(3,0),(2510885684357,0),(7,0),(3,0),(5,0),(11222385819509,0),(3,0),(7665448485053,0),(12005833342469,0),(3,0),(13,0),(12133566579437,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(20877144061901,0),(7,0),(3,0),(21870057236645,0),(13,0),(3,0),(11,0),(5,0),(3,0),(21413842669661,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1415619985 1396910592 2 := block (n:=44) z_1_2_1_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_63 : safe 1415619985 1396910592 3 63 44 :=
  scan_sound 1415619985 1396910592 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(71964847884059,0),(3,0),(65,0),(5,0),(3,0),(192230945548813,0),(7,0),(3,0),(5,0),(103096735604117,0),(3,0),(170309934576505,0),(65,0),(3,0),(233327545107031,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(305307149887855,0),(7,0),(3,0),(115,0),(388992718196855,0),(3,0),(11,0),(5,0),(3,0),(369131331030697,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1415619985 1396910592 3 := block (n:=44) z_1_2_1_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_63 : safe 1415619985 1396910592 4 63 44 :=
  scan_sound 1415619985 1396910592 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(52485188274298229,0),(3,0),(36367299199784165,0),(5,0),(3,0),(46749718270162133,0),(7,0),(3,0),(5,0),(15876194216652725,0),(3,0),(16643900709078917,0),(120395982685925333,0),(3,0),(115736948135894213,0),(189486670553556965,0),(3,0),(184446286420791413,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(305,0),(7,0),(3,0),(341109879811357973,0),(148789598106825029,0),(3,0),(11,0),(5,0),(3,0),(583716190640623301,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1415619985 1396910592 4 := block (n:=44) z_1_2_1_1_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_63 : safe 1415619985 1396910592 5 63 8 :=
  scan_sound 1415619985 1396910592 5 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1415619985 1396910592 5 := block (n:=8) z_1_2_1_1_15_63 (by decide)
private lemma b_1_2_1_1_16 : barrier 1415619985 1396910592 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1415619985 1396910592 [] := by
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

private lemma row_1_2_1_1 : certified 23206885 22530816 [61] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 2868034269773 (by decide)) (takeCase (fun _ => quick 59792443808849 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 997896055 969337152 [61] := branch (takeCase (fun _ => quick 28301902367 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 38025444665447 (by decide)) (takeCase (fun _ => quick 2697228397806323 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 42909530365 41682009600 [61] := branch (takeCase (fun _ => quick 362398961117 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1652923803778997 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1845109805695 1792326924864 [61] := branch (takeCase (fun _ => quick 74296576160279 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 79339721644885 77070058281216 [61] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [43, 61] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_2_1 : certified 533758355 519147552 [61] := branch (takeCase (fun _ => quick 12975379027 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 49103621710651 (by decide)) (takeCase (fun _ => quick 870186029642263 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 22951609265 22335143544 [61] := branch (takeCase (fun _ => quick 211032305353 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 944223142039153 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 986919198395 960422971200 [61] := branch (takeCase (fun _ => quick 4016715924139 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 42437525530985 41298199560408 [61] := branch (takeCase (fun _ => quick 816933721932001 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [43, 61] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 12276442165 11941332480 [61] := branch (takeCase (fun _ => quick 124380531941 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 415969176582269 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 527887013095 513748690560 [61] := branch (takeCase (fun _ => quick 6299418334511 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 22699141563085 22091465088000 [61] := branch (takeCase (fun _ => quick 224154398421773 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 976063087212655 949933270177920 [61] := branch (takeCase (fun _ => quick 7458700574324903 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [43, 61] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 282358169795 274651585824 [61] := branch (takeCase (fun _ => quick 9207811968163 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13586151948143755 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 12141401301185 11816260271928 [61] := branch (takeCase (fun _ => quick 577685643131209 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 522080255950955 508105433774400 [61] := branch (takeCase (fun _ => quick 5483600505647611 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [43, 61] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6494237905285 6316987412736 [61] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 279252229927255 271774026643392 [61] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [43, 61] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 149367471821555 145290711431712 [61] := branch (takeCase (fun _ => quick 1325768566342963 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [43, 61] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [43, 61] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 43, 61] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_63 : safe 26896779715 26544967680 1 63 45 :=
  scan_sound 26896779715 26544967680 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(362515371833,0),(3,0),(149827302445,0),(5,0),(3,0),(240657114223,0),(7,0),(3,0),(5,0),(31655685623,0),(3,0),(24094280011,0),(65,0),(3,0),(182310705541,0),(214521199763,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(360609303017,0),(3,0),(568118126941,0),(7,0),(3,0),(115,0),(72354223013,0),(3,0),(11,0),(5,0),(3,0),(156575307643,0),(95,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 26896779715 26544967680 1 := block (n:=45) z_1_3_1_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_63 : safe 26896779715 26544967680 2 63 45 :=
  scan_sound 26896779715 26544967680 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(5912210334215,0),(7,0),(3,0),(5,0),(20677323677015,0),(3,0),(23404594892783,0),(18373357912199,0),(3,0),(65,0),(58541755781375,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12483112759703,0),(3,0),(44820590717087,0),(7,0),(3,0),(62241301547879,0),(65,0),(3,0),(11,0),(5,0),(3,0),(13841988928463,0),(110456085231911,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 26896779715 26544967680 2 := block (n:=45) z_1_3_1_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_63 : safe 26896779715 26544967680 3 63 45 :=
  scan_sound 26896779715 26544967680 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(266604119854553,0),(3,0),(65,0),(5,0),(3,0),(1404309357033823,0),(7,0),(3,0),(5,0),(1429656558135479,0),(3,0),(1802558080010179,0),(65,0),(3,0),(2658174712194349,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9838016341603049,0),(3,0),(5185383971595445,0),(7,0),(3,0),(115,0),(9075182282773133,0),(3,0),(11,0),(5,0),(3,0),(11252406856549843,0),(1235,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 26896779715 26544967680 3 := block (n:=45) z_1_3_1_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_63 : safe 26896779715 26544967680 4 63 21 :=
  scan_sound 26896779715 26544967680 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(41860500780338519,0),(3,0),(102462727478792231,0),(5,0),(3,0),(167449111634534519,0),(7,0),(3,0),(5,0),(133213709383471127,0),(3,0),(412660453203063047,0),(442517985143192951,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 26896779715 26544967680 4 := block (n:=21) z_1_3_1_1_14_63 (by decide)
private lemma b_1_3_1_1_15 : barrier 26896779715 26544967680 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 26896779715 26544967680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 26896779715 26544967680 [] := by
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

private lemma row_1_3_1_1 : certified 440930815 428144640 [61] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 11144249976863 (by decide)) (takeCase (fun _ => quick 869307809291147 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 18960025045 18419950080 [61] := branch (takeCase (fun _ => quick 187157742917 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 205233381693917 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 815281076935 792067584000 [61] := branch (takeCase (fun _ => quick 5905916145743 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 35057086308205 34058915842560 [61] := branch (takeCase (fun _ => quick 192663490998893 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [43, 61] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 10141408745 9865166080 [61] := branch (takeCase (fun _ => quick 59245827969 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 385734379986233 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 436080576035 424426349760 [61] := branch (takeCase (fun _ => quick 3947750833795 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 18751464769505 18250557248000 [61] := branch (takeCase (fun _ => quick 66499457276041 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 806312985088715 784774185872320 [61] := branch (takeCase (fun _ => quick 4953163605264027 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [43, 61] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 233252401135 226916659200 [61] := branch (takeCase (fun _ => quick 2700304423463 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5831745572902703 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 10029853248805 9762573542400 [61] := branch (takeCase (fun _ => quick 79535344387061 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 431283689698615 419795819520000 [61] := branch (takeCase (fun _ => quick 2626603099548767 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [43, 61] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5364805226105 5219101000960 [61] := branch (takeCase (fun _ => quick 37211294287473 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 230686624722515 224539958973120 [61] := branch (takeCase (fun _ => quick 1324790205893971 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [43, 61] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 123390520200415 120039340861440 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [43, 61] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [43, 61] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 43, 61] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 8377685485 8134807296 [61] := branch (takeCase (fun _ => quick 391928530925 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 1112204897975621 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 360240475855 349981595712 [61] := branch (takeCase (fun _ => quick 2121713752775 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 43296198568779599 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 15490340461765 15049393497600 [61] := branch (takeCase (fun _ => quick 158782710456917 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 666084639855895 647124105278784 [61] := branch (takeCase (fun _ => quick 23439492711241727 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [43, 61] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 192686766155 187439518112 [61] := branch (takeCase (fun _ => quick 8248492714459 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 41595467125682051 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 8285530944665 8064159267864 [61] := branch (takeCase (fun _ => quick 497829479989489 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 356277830620595 346763108507200 [61] := branch (takeCase (fun _ => quick 2342940249092979 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [43, 61] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4431795621565 4311447866880 [61] := branch (takeCase (fun _ => quick 12646875491357 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 190567211727295 185490245727360 [61] := branch (takeCase (fun _ => quick 1961884396360919 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [43, 61] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 101931299295995 99163639888544 [61] := branch (takeCase (fun _ => quick 1087562988022827 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [43, 61] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [43, 61] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 43, 61] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 159176024215 154561397760 [61] := branch (takeCase (fun _ => quick 1392228836351 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 657353097532487 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6844569041245 6649652862720 [61] := branch (takeCase (fun _ => quick 56866727364989 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 294316468773535 285938585856000 [61] := branch (takeCase (fun _ => quick 2138784728483063 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [43, 61] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3661048556945 3561352206720 [61] := branch (takeCase (fun _ => quick 13955601347161 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 157425087948635 153219084711840 [61] := branch (takeCase (fun _ => quick 604757546564491 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [43, 61] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 84204116809735 81917540812800 [61] := branch (takeCase (fun _ => quick 320235031801103 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [43, 61] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [43, 61] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 43, 61] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3024344460085 2936666616576 [61] := branch (takeCase (fun _ => quick 2100514730981 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 130046811783655 126343406935872 [61] := branch (takeCase (fun _ => quick 1181889530219183 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [43, 61] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 69559922581955 67665693290272 [61] := branch (takeCase (fun _ => quick 834264247281571 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [43, 61] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [43, 61] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 43, 61] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 57462544741615 55796665774080 [61] := branch (takeCase (fun _ => quick 117680377105703 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [43, 61] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2_1 : certified 1321638529057145 1285648173877760 [61] := branch (takeCase (fun _ => quick 3167453219430769 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [43, 61] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [43, 61] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 43, 61] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1091788350090685 1060136649766656 [61] := branch (takeCase (fun _ => quick 44736154382208797 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [43, 61] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [43, 61] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 43, 61] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [43, 61] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 43, 61] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [43, 61] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 43, 61] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 43, 61] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

private lemma row_2_1_1_1 : certified 15878395 15459840 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2 : certified 682770985 665124480 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 29359152355 28600704000 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1262443551265 1229830623360 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 54285072704395 52882717155840 [61] := branch (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [43, 61] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_2_1 : certified 365203085 356220480 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 15703732655 15325576560 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 675260504165 659007888000 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 29036201679095 28337347279920 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 1248556672201085 1218505941132480 [61] := branch (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [43, 61] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8399670955 8193715200 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 361185851065 352515974400 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 15530991595795 15158373120000 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 667832638619185 651810230380800 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [43, 61] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 193192431965 188456093760 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 8307274574495 8107895124720 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 357212806703285 348643773456000 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [43, 61] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4443425935195 4334490800640 [61] := branch (takeCase (fun _ => quick 51545 (by decide)) (takeCase (fun _ => quick 51545 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 191067315213385 186481615582080 [61] := branch (takeCase (fun _ => quick 51545 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [43, 61] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 102198796509485 99693289058880 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [43, 61] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [43, 61] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 43, 61] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

private lemma row_2_2_1_1 : certified 301689505 294509952 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 12972648715 12670621344 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 557823894745 544843411200 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 23986427474035 23428273375008 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 1031416381383505 1007415761818752 [61] := branch (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [43, 61] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6938858615 6786000144 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 298370920445 291952233468 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 12829949579135 12554100266400 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 551687831902805 539826465682476 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [43, 61] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 159593748145 156090274560 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6862531170235 6715429312320 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 295088840320105 288767007936000 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [43, 61] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3670656207335 3590088586128 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 157838216915405 154455402125916 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [43, 61] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 84425092768705 82572049752192 [61] := branch (takeCase (fun _ => quick 10309 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [43, 61] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [43, 61] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 43, 61] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5732100595 5596462080 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 246480325585 240775061760 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 10598654000155 10353454848000 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 455742122006665 445198685656320 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [43, 61] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 131838313685 128951813760 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5669047488455 5547858714720 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 243769042003565 238560855456000 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [43, 61] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 3032281214755 2966124902400 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 130388092234465 127610782732800 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [43, 61] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 69742467939365 68221105941120 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [43, 61] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [43, 61] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 43, 61] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 108909911305 106333552512 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4683126186115 4574759429664 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 201374426002945 196717072147200 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [43, 61] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2504927960015 2450102272464 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 107711902280645 105410081858508 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [43, 61] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 57613343080345 56356782831360 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [43, 61] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4_1 : certified 1325106890847935 1296210435685968 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [43, 61] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [43, 61] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 43, 61] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2069288314795 2020338270720 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 88979397536185 86920462419840 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [43, 61] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 47593631240285 46551960987840 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [43, 61] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3_1 : certified 1094653518526555 1070779283481600 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [43, 61] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [43, 61] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 43, 61] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 39316477981105 38386427916672 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [43, 61] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 904278993565415 884487276579984 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [43, 61] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [43, 61] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 43, 61] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 747013081640995 729342131189760 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [43, 61] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [43, 61] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 43, 61] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [43, 61] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 43, 61] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [43, 61] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 43, 61] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 43, 61] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_63 : safe 12591567235 12465868800 1 63 48 :=
  scan_sound 12591567235 12465868800 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(185355519883,0),(65,0),(3,0),(25511130949,0),(112509976787,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(276621867689,0),(3,0),(97802180893,0),(7,0),(3,0),(115,0),(285887498597,0),(3,0),(11,0),(5,0),(3,0),(282261838267,0),(95,0),(3,0),(5,0),(64645707779,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_159 : safe 12591567235 12465868800 1 159 21 :=
  scan_sound 12591567235 12465868800 1 159 [(3,0),(7,0),(131830247741,0),(3,0),(207857029969,0),(13,0),(3,0),(217422995731,0),(5,0),(3,0),(235373235277,0),(65,0),(3,0),(5,0),(11,0),(3,0),(118769915113,0),(402587699351,0),(3,0),(490191700459,0),(273357909617,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 12591567235 12465868800 1 := block (n:=69) (join z_3_1_1_1_11_63 z_3_1_1_1_11_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_63 : safe 12591567235 12465868800 2 63 48 :=
  scan_sound 12591567235 12465868800 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(4454915072303,0),(7764944405447,0),(3,0),(65,0),(102954974783,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(14772289155287,0),(3,0),(16355205172703,0),(7,0),(3,0),(42768443696807,0),(65,0),(3,0),(11,0),(5,0),(3,0),(18721513065743,0),(27226782377063,0),(3,0),(5,0),(19629057607967,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_159 : safe 12591567235 12465868800 2 159 21 :=
  scan_sound 12591567235 12465868800 2 159 [(3,0),(7,0),(95,0),(3,0),(36443726635847,0),(13,0),(3,0),(12264227352767,0),(5,0),(3,0),(52109997567743,0),(26077096029263,0),(3,0),(5,0),(11,0),(3,0),(845,0),(29006648948567,0),(3,0),(95,0),(49360726617863,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 12591567235 12465868800 2 := block (n:=69) (join z_3_1_1_1_12_63 z_3_1_1_1_12_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_63 : safe 12591567235 12465868800 3 63 48 :=
  scan_sound 12591567235 12465868800 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(329880061112323,0),(65,0),(3,0),(616445202387181,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2066807852377001,0),(3,0),(3833353697691253,0),(7,0),(3,0),(115,0),(6542059871700557,0),(3,0),(11,0),(5,0),(3,0),(773887880206867,0),(1235,0),(3,0),(5,0),(2704245582474731,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_159 : safe 12591567235 12465868800 3 159 21 :=
  scan_sound 12591567235 12465868800 3 159 [(3,0),(7,0),(1945746698821589,0),(3,0),(6069887291526241,0),(13,0),(3,0),(10222957373855899,0),(5,0),(3,0),(4758804577457797,0),(65,0),(3,0),(5,0),(11,0),(3,0),(116053640585833,0),(15871484080068119,0),(3,0),(9213779019278371,0),(9578111583764417,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 12591567235 12465868800 3 := block (n:=69) (join z_3_1_1_1_13_63 z_3_1_1_1_13_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_63 : safe 12591567235 12465868800 4 63 30 :=
  scan_sound 12591567235 12465868800 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(45158525396800583,0),(124394190608430263,0),(3,0),(126198893442013703,0),(259465046767198823,0),(3,0),(367863021989746583,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 12591567235 12465868800 4 := block (n:=30) z_3_1_1_1_14_63 (by decide)
private lemma b_3_1_1_1_15 : barrier 12591567235 12465868800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 12591567235 12465868800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 12591567235 12465868800 [] := by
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

private lemma row_3_1_1_1 : certified 206419135 201062400 [61] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 8945550912863 (by decide)) (takeCase (fun _ => quick 180234005879243 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 8876022805 8650252800 [61] := branch (takeCase (fun _ => quick 84911675141 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5480531939741 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 381668980615 371965440000 [61] := branch (takeCase (fun _ => quick 4524279585167 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 16411766166445 15994518489600 [61] := branch (takeCase (fun _ => quick 66133554681389 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 705705945157135 687764299622400 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [43, 61] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4747640105 4632812800 [61] := branch (takeCase (fun _ => quick 27017432641 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 96614279049721 (by decide)) (takeCase (fun _ => quick 3730264458988141 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 204148524515 199316241600 [61] := branch (takeCase (fun _ => quick 94632295747 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 803044552194667 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 8778386554145 8570703680000 [61] := branch (takeCase (fun _ => quick 18186627635529 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 377470621828235 368540363531200 [61] := branch (takeCase (fun _ => quick 1431081560986843 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [43, 61] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 109195722415 106563072000 [61] := branch (takeCase (fun _ => quick 1204117460327 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 4216933992114287 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4695416063845 4584633984000 [61] := branch (takeCase (fun _ => quick 43480661118389 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 201902890745335 197141683200000 [61] := branch (takeCase (fun _ => quick 1580770263237023 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [43, 61] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2511501615545 2450959033600 [61] := branch (takeCase (fun _ => quick 14655747869489 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 107994569468435 105446942059200 [61] := branch (takeCase (fun _ => quick 1225783039678483 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [43, 61] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 57764537157535 56372066150400 [61] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [43, 61] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6_1 : certified 1328584354623305 1296557529836800 [61] := branch (takeCase (fun _ => quick 15645499279870241 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [43, 61] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [43, 61] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 43, 61] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3921963565 3830238720 [61] := branch (takeCase (fun _ => quick 38501942189 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 17491545143045 (by decide)) (takeCase (fun _ => quick 645553287498857 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 168644433295 164787315840 [61] := branch (takeCase (fun _ => quick 768295463303 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2532268616683919 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 7251710631685 7085941632000 [61] := branch (takeCase (fun _ => quick 62116724406293 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 311823557162455 304695577226880 [61] := branch (takeCase (fun _ => quick 1627193721462719 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [43, 61] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 90205161995 88255083840 [61] := branch (takeCase (fun _ => quick 458124655963 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 506430222036547 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3878821965785 3796974402480 [61] := branch (takeCase (fun _ => quick 27770572328305 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 166789344528755 163271905104000 [61] := branch (takeCase (fun _ => quick 38993071680691 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [43, 61] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 2074718725885 2030026521600 [61] := branch (takeCase (fun _ => quick 22617280534493 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 89212905213055 87337277395200 [61] := branch (takeCase (fun _ => quick 921005672867351 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [43, 61] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 47718530695355 46690769590080 [61] := branch (takeCase (fun _ => quick 468486577554475 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [43, 61] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5_1 : certified 1097526205993165 1073887860165120 [61] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [43, 61] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [43, 61] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 43, 61] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 74517307735 72784588800 [61] := branch (takeCase (fun _ => quick 24012273983 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2398401070577543 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 3204244232605 3131391513600 [61] := branch (takeCase (fun _ => quick 2198683782461 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 137782502002015 134651489280000 [61] := branch (takeCase (fun _ => quick 327810322312247 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [43, 61] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1713898077905 1677078233600 [61] := branch (takeCase (fun _ => quick 16311964877081 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 73697617349915 72152479459200 [61] := branch (takeCase (fun _ => quick 820504287640267 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [43, 61] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 39419655791815 38575832064000 [61] := branch (takeCase (fun _ => quick 277380104509007 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [43, 61] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 906652083211745 887247170163200 [61] := branch (takeCase (fun _ => quick 7933587234980489 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [43, 61] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [43, 61] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 43, 61] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1415828846965 1382917240320 [61] := branch (takeCase (fun _ => quick 16368588684197 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 60880640419495 59496871271040 [61] := branch (takeCase (fun _ => quick 613871989810031 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [43, 61] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 32564063480195 31864718079040 [61] := branch (takeCase (fun _ => quick 28173608242595 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [43, 61] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 748973460044485 732946137369600 [61] := branch (takeCase (fun _ => quick 1346113959927893 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [43, 61] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [43, 61] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 43, 61] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 26900748092335 26275437619200 [61] := branch (takeCase (fun _ => quick 276480715663463 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 1156732167970405 1130440986662400 [61] := branch (takeCase (fun _ => quick 1488442236659381 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [43, 61] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 618717206123705 605429875142400 [61] := branch (takeCase (fun _ => quick 2256723920420401 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [43, 61] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [43, 61] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 43, 61] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 511114213754365 499233324817920 [61] := branch (takeCase (fun _ => quick 4967705480442077 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [43, 61] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [43, 61] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 43, 61] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [43, 61] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 43, 61] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [43, 61] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 43, 61] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [43, 61] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 43, 61] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 43, 61] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2683448755 2613895680 [61] := branch (takeCase (fun _ => quick 8622232691 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 99471393440795 (by decide)) (takeCase (fun _ => quick 6737388749122871 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 115388296465 112456920960 [61] := branch (takeCase (fun _ => quick 1005136197593 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3019872463616465 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4961696747995 4835707008000 [61] := branch (takeCase (fun _ => quick 59500865518859 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 213352960163785 207935460750720 [61] := branch (takeCase (fun _ => quick 81336695162273 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [43, 61] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 61719321365 60228512960 [61] := branch (takeCase (fun _ => quick 150927694341 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1958801365657501 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2653930818695 2591194887120 [61] := branch (takeCase (fun _ => quick 2761899440143 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 114119025203885 111422748976000 [61] := branch (takeCase (fun _ => quick 1060408414559533 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [43, 61] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1419544391395 1385364710400 [61] := branch (takeCase (fun _ => quick 174025656899 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 61040408829985 59602168108800 [61] := branch (takeCase (fun _ => quick 290522641991753 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [43, 61] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 32649521002085 31863497251520 [61] := branch (takeCase (fun _ => quick 93739141662645 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [43, 61] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 750938983047955 732860545697280 [61] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [43, 61] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [43, 61] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 43, 61] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 50985526345 49794712704 [61] := branch (takeCase (fun _ => quick 552315966497 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 3152950504952537 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2192377632835 2142304344288 [61] := branch (takeCase (fun _ => quick 122178750553571 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 94272238211905 92120218502400 [61] := branch (takeCase (fun _ => quick 545163477918761 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [43, 61] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1172667105935 1147353171888 [61] := branch (takeCase (fun _ => quick 31718889620647 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 50424685555205 49362262599636 [61] := branch (takeCase (fun _ => quick 1732250042225533 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [43, 61] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 26971343436505 26391197733120 [61] := branch (takeCase (fun _ => quick 47973402076433 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 1159767767769715 1135421302472640 [61] := branch (takeCase (fun _ => quick 12838101112295219 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [43, 61] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 620340899039615 606999622641456 [61] := branch (takeCase (fun _ => quick 5863959973120951 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [43, 61] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [43, 61] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 43, 61] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 968725000555 946230236160 [61] := branch (takeCase (fun _ => quick 7517165002619 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 41655175023865 40709405387520 [61] := branch (takeCase (fun _ => quick 102208244501489 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [43, 61] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 22280675012765 21802721691520 [61] := branch (takeCase (fun _ => quick 241432468501309 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 958069025548895 938012549137440 [61] := branch (takeCase (fun _ => quick 8978301262152055 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [43, 61] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 512455525293595 501502025164800 [61] := branch (takeCase (fun _ => quick 3452740728462539 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [43, 61] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [43, 61] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 43, 61] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 18405775010545 17978505181824 [61] := branch (takeCase (fun _ => quick 1110300911357177 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 791448325453435 773484325208928 [61] := branch (takeCase (fun _ => quick 30564877645672043 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [43, 61] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 423332825242535 414254723564528 [61] := branch (takeCase (fun _ => quick 4593774206627343 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [43, 61] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [43, 61] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 43, 61] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 349709725200355 341591729149440 [61] := branch (takeCase (fun _ => quick 3892700577337667 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [43, 61] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [43, 61] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 43, 61] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [43, 61] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [43, 61] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 43, 61] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [43, 61] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [43, 61] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 43, 61] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [43, 61] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 43, 61] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 43, 61] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 34884833815 33980728320 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1500047854045 1461943607040 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 64502057723935 62864347392000 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [43, 61] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 802351177745 782972615040 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 34501100643035 33685617278880 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [43, 61] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 18454077088135 18009786009600 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 793525314789805 774830111731200 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [43, 61] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 424443773027105 414226494084480 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [43, 61] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [43, 61] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 43, 61] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 662811842485 647332874496 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 28500909226855 27850025714112 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 1225539096754765 1197565817817600 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [43, 61] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 15244672377155 14915628316512 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 655520912217665 641711009162664 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [43, 61] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 350627464674565 343086423482880 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [43, 61] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [43, 61] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 43, 61] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 12593425007215 12301023651840 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 541517275310245 529223585748480 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [43, 61] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 289648775165945 283436086644480 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [43, 61] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [43, 61] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [43, 61] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 43, 61] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 239275075137085 233721148421376 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [43, 61] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [43, 61] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [43, 61] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 43, 61] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [43, 61] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [43, 61] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 43, 61] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [43, 61] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [43, 61] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 43, 61] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [43, 61] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 43, 61] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 43, 61] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 453502839595 441749552640 [61] := branch (takeCase (fun _ => quick 1435998760379 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 19500622102585 19005270526080 [61] := branch (takeCase (fun _ => quick 121932363204785 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 838526750411155 817236672384000 [61] := branch (takeCase (fun _ => quick 3349822754469011 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [43, 61] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 10430565310685 10178645942080 [61] := branch (takeCase (fun _ => quick 44519085359613 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 448514308359455 437913108371760 [61] := branch (takeCase (fun _ => quick 1153316150417239 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [43, 61] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 239903002145755 234127262899200 [61] := branch (takeCase (fun _ => quick 333375820235531 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [43, 61] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [43, 61] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [43, 61] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 43, 61] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 8616553952305 8415328977792 [61] := branch (takeCase (fun _ => quick 403190645647289 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 370511819949115 362050403521824 [61] := branch (takeCase (fun _ => quick 16958818718844779 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [43, 61] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 198180740903015 193903205196624 [61] := branch (takeCase (fun _ => quick 2564844011584783 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [43, 61] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [43, 61] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [43, 61] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 43, 61] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 163714525093795 159913338055680 [61] := branch (takeCase (fun _ => quick 720707726926211 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [43, 61] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [43, 61] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [43, 61] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 43, 61] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [43, 61] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 43, 61] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [43, 61] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 43, 61] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [43, 61] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 43, 61] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 43, 61] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5895536914735 5742744268800 [61] := branch (takeCase (fun _ => quick 50240788025063 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 253508087333605 247068520473600 [61] := branch (takeCase (fun _ => quick 917301220366901 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [43, 61] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 135597349038905 132322399193600 [61] := branch (takeCase (fun _ => quick 1531522956367281 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [43, 61] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [43, 61] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 43, 61] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 112015201379965 109399278320640 [61] := branch (takeCase (fun _ => quick 1021135060557917 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [43, 61] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [43, 61] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 43, 61] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [43, 61] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 43, 61] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [43, 61] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 43, 61] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [43, 61] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 43, 61] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 43, 61] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 76641979891555 74655675578880 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [43, 61] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [43, 61] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 43, 61] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [43, 61] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 43, 61] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [43, 61] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 43, 61] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [43, 61] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 43, 61] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 43, 61] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 996345738590215 970523782609920 [61] := branch (takeCase (fun _ => quick 6004085836647695 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [43, 61] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [43, 61] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 43, 61] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [43, 61] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 43, 61] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [43, 61] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 43, 61] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 43, 61] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [43, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [43, 61] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 43, 61] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [43, 61] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 43, 61] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 43, 61] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [43, 61] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 43, 61] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [43, 61] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 43, 61] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 43, 61] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [43, 61] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 43, 61] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 43, 61] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 43, 61] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 43, 61] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 43, 61] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 43, 61] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43, 57, 61, 65, 69, 95, 115, 129, 183, 195, 215, 247, 285, 299, 305, 345, 437, 559, 645, 741, 793, 817, 897, 915, 989, 1159, 1235, 1311, 1403, 1495, 1677, 2185, 2379, 2451, 2623, 2795, 2967, 3477, 3705, 3965, 4085, 4209, 4485, 4945, 5681, 5795, 6555, 7015, 7869, 8385, 10621, 11895, 12255, 12857, 13115, 14835, 15067, 17043, 17385, 18239, 18791, 21045, 26657, 28405, 31863, 34099, 38571, 39345, 45201, 49837, 53105, 54717, 56373, 60329, 64285, 75335, 79971, 85215, 91195, 93955, 102297, 133285, 149511, 159315, 170495, 180987, 192855, 226005, 244283, 249185, 273585, 281865, 301645, 346541, 399855, 511485, 647881, 732849, 747555, 784277, 904935, 1039623, 1146251, 1221415, 1732705, 1943643, 2352831, 3239405, 3438753, 3664245, 3921385, 5198115, 5731255, 9718215, 11764155, 14901263, 17193765, 44703789, 74506315]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 223518945 39 31 216452895 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 63 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*43^g*61^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*43^g*61^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 61 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 223518945 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 61))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 63^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 63^8 ≤ m := by
      rw [show 63^8=63^7*63 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 223518945*63^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 63 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 63) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=61) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*43^g*61^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (61^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 43),
      sigSum (by norm_num : Nat.Prime 61)]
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
  have lim : 3*N*63^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 223518945 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*61^(h-1)*m
  have en : 3*N*m = 223518945*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 61) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (44703789*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 223518945*M = 44703789*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (44703789*M) := (show Odd 44703789 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 43 by decide).pow).mul (show Odd 61 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (61, 1, false)] 63 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*43^e5*61^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := caseK
