import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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

private def limit (N D : ℕ) := max 85 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*85*(3000000*85) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*85+1) ≤ N*u*(3000000*85) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*85+1) ≤ N*u^2*(3000000*85))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 85 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*85^3*(3000000*85)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*85 ≤ q := by omega
  have pp : 85 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*85 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 85^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<85) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 85^3 ≤ p^a*q^(b-1) := by
      have l : 85^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 85^3=85*85^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 85 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*85+1) ≤ N*p^a*(3000000*85) := by
    have t : D*(u+1)*(3000000*85+1) ≤ N*u*(3000000*85) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*85+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*85 ≤ q-3000000*85 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    85 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 85 n)
    (cap : 10^21 ≤ 3*(N*(85+2*n)^a)*(85+2*n) ∨
      D*(85+2*n)^2 ≤ N*(84+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 85+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (84+2*n) (by omega)
      rw [show 84+2*n+1 = 85+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (84+2*n)^2*x) eq
      have pos : 0 < (84+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-42) (by omega)
  rw [show 85+2*(k-42)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*85^2≤N*84^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*85^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*85^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*85^2) :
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
private lemma z_1_1_1_1_11_85 : safe 73086065 72253440 1 85 46 :=
  scan_sound 73086065 72253440 1 85 [(5,0),(3,0),(522404573,39),(7,0),(3,0),(5,0),(574366453,33),(3,0),(1204618673,31),(65,0),(3,0),(935300543,27),(1204766473,27),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1795233451,20),(3,0),(1514501063,19),(7,0),(3,0),(115,0),(1700547103,17),(3,0),(11,0),(5,0),(3,0),(1539863873,14),(95,0),(3,0),(5,0),(1232213401,13),(3,0),(7,0),(1011851815,12),(3,0),(855742499,11),(13,0),(3,0),(2411295689,11),(5,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 73086065 72253440 1 := block (n:=46) z_1_1_1_1_11_85 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_85 : safe 73086065 72253440 2 85 46 :=
  scan_sound 73086065 72253440 2 85 [(5,0),(3,0),(15637292581,0),(7,0),(3,0),(5,0),(115912506133,0),(3,0),(17472507229,0),(99471956389,0),(3,0),(65,0),(114999154573,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(79285375957,0),(3,0),(79269172333,0),(7,0),(3,0),(154646035525,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(180126771589,0),(3,0),(5,0),(187548877357,0),(3,0),(7,0),(95,0),(3,0),(223222824997,0),(13,0),(3,0),(199045936909,0),(5,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 73086065 72253440 2 := block (n:=46) z_1_1_1_1_12_85 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_85 : safe 73086065 72253440 3 85 46 :=
  scan_sound 73086065 72253440 3 85 [(5,0),(3,0),(1156122278573,0),(7,0),(3,0),(5,0),(13248302303029,0),(3,0),(1801195863449,0),(65,0),(3,0),(4485029200439,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10986821517739,0),(3,0),(5130679985231,0),(7,0),(3,0),(115,0),(38300543927383,0),(3,0),(11,0),(5,0),(3,0),(21748886032073,0),(1235,0),(3,0),(5,0),(17219974638289,0),(3,0),(7,0),(2684740211311,0),(3,0),(63984055789139,0),(13,0),(3,0),(27425359936481,0),(5,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 73086065 72253440 3 := block (n:=46) z_1_1_1_1_13_85 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_85 : safe 73086065 72253440 4 85 46 :=
  scan_sound 73086065 72253440 4 85 [(5,0),(3,0),(460062287274613,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(1082756111087989,0),(3,0),(655833988794469,0),(155,0),(3,0),(2018793635298325,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(585394839218389,0),(3,0),(3508286150748997,0),(7,0),(3,0),(1013198402619061,0),(317827521632485,0),(3,0),(11,0),(5,0),(3,0),(1317994524689509,0),(3808235754416437,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(7166054820943477,0),(13,0),(3,0),(10249123209620101,0),(5,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 73086065 72253440 4 := block (n:=46) z_1_1_1_1_14_85 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_85 : safe 73086065 72253440 5 85 22 :=
  scan_sound 73086065 72253440 5 85 [(5,0),(3,0),(29903050583363453,0),(7,0),(3,0),(5,0),(7651774910446453,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(323761388654713,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 73086065 72253440 5 := block (n:=22) z_1_1_1_1_15_85 (by decide)
private lemma b_1_1_1_1_16 : barrier 73086065 72253440 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 73086065 72253440 [] := by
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

private lemma row_1_1_1_1 : certified 880555 860160 [83] := branch (takeCase row_1_1_1_1_1 (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3810687145247 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_85 : safe 2265668015 2242114560 1 85 48 :=
  scan_sound 2265668015 2242114560 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(32821647979,0),(3,0),(39105011759,0),(65,0),(3,0),(31128809057,0),(23004386263,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(54459623413,0),(3,0),(48511043417,0),(7,0),(3,0),(115,0),(7457920513,0),(3,0),(11,0),(5,0),(3,0),(33531713183,0),(95,0),(3,0),(5,0),(41482748743,0),(3,0),(7,0),(43422113017,0),(3,0),(52972361597,0),(13,0),(3,0),(27946780439,0),(5,0),(3,0),(12655473353,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_181 : safe 2265668015 2242114560 1 181 6 :=
  scan_sound 2265668015 2242114560 1 181 [(65,0),(3,0),(5,0),(11,0),(3,0),(56796566837,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2265668015 2242114560 1 := block (n:=54) (join z_1_1_1_2_11_85 z_1_1_1_2_11_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_85 : safe 2265668015 2242114560 2 85 48 :=
  scan_sound 2265668015 2242114560 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(129350101579,0),(3,0),(2372975046403,0),(681127722427,0),(3,0),(65,0),(3885001585363,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4076324738443,0),(3,0),(4079485274611,0),(7,0),(3,0),(6557015345947,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(8049211601371,0),(3,0),(5,0),(6554059334707,0),(3,0),(7,0),(95,0),(3,0),(4498544096059,0),(13,0),(3,0),(7270019711827,0),(5,0),(3,0),(4263132129427,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_181 : safe 2265668015 2242114560 2 181 6 :=
  scan_sound 2265668015 2242114560 2 181 [(12004694966179,0),(3,0),(5,0),(11,0),(3,0),(2015,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2265668015 2242114560 2 := block (n:=54) (join z_1_1_1_2_12_85 z_1_1_1_2_12_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_85 : safe 2265668015 2242114560 3 85 48 :=
  scan_sound 2265668015 2242114560 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(176353846427179,0),(3,0),(456456647437127,0),(65,0),(3,0),(357575121640169,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(692705708186869,0),(3,0),(823260491568593,0),(7,0),(3,0),(115,0),(535416611034313,0),(3,0),(11,0),(5,0),(3,0),(223377312322583,0),(1235,0),(3,0),(5,0),(1160615503554319,0),(3,0),(7,0),(645831971947441,0),(3,0),(916067079881549,0),(13,0),(3,0),(374588240274431,0),(5,0),(3,0),(245876099484833,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_181 : safe 2265668015 2242114560 3 181 6 :=
  scan_sound 2265668015 2242114560 3 181 [(65,0),(3,0),(5,0),(11,0),(3,0),(1628434960553141,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2265668015 2242114560 3 := block (n:=54) (join z_1_1_1_2_13_85 z_1_1_1_2_13_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_85 : safe 2265668015 2242114560 4 85 44 :=
  scan_sound 2265668015 2242114560 4 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(17339553122710507,0),(3,0),(25334750483817211,0),(155,0),(3,0),(26559216630771019,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(66840047318962315,0),(3,0),(38073848067220507,0),(7,0),(3,0),(23005531336285867,0),(86284245456902779,0),(3,0),(11,0),(5,0),(3,0),(94157216157690619,0),(70032904783402027,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(156118275348666091,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2265668015 2242114560 4 := block (n:=44) z_1_1_1_2_14_85 (by decide)
private lemma b_1_1_1_2_15 : barrier 2265668015 2242114560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 2265668015 2242114560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2265668015 2242114560 [] := by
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

private lemma row_1_1_1_2 : certified 27297205 26691840 [83] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 78955010842625 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [83] := branch (takeCase (fun _ => quick 99323898187 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [83] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [83] := branch (takeCase (fun _ => quick 149118386855947 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 83] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_85 : safe 1680979495 1664839680 1 85 48 :=
  scan_sound 1680979495 1664839680 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(9534767257,0),(30254319071,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12962203277,0),(3,0),(4036331473,0),(7,0),(3,0),(115,0),(17688068921,0),(3,0),(11,0),(5,0),(3,0),(30311298151,0),(95,0),(3,0),(5,0),(2820724175,0),(3,0),(7,0),(45218310257,0),(3,0),(39509574613,0),(13,0),(3,0),(2409723679,0),(5,0),(3,0),(12061287361,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_181 : safe 1680979495 1664839680 1 181 14 :=
  scan_sound 1680979495 1664839680 1 181 [(65,0),(3,0),(5,0),(11,0),(3,0),(8730417613,0),(51063167411,0),(3,0),(53552093527,0),(53649699701,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1680979495 1664839680 1 := block (n:=62) (join z_1_1_2_1_11_85 z_1_1_2_1_11_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_85 : safe 1680979495 1664839680 2 85 48 :=
  scan_sound 1680979495 1664839680 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(3295716210683,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4858560443123,0),(3,0),(657611984411,0),(7,0),(3,0),(3865944347651,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(4591356422339,0),(3,0),(5,0),(6488687142491,0),(3,0),(7,0),(95,0),(3,0),(2269756005155,0),(13,0),(3,0),(4986828514427,0),(5,0),(3,0),(5352675765179,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_181 : safe 1680979495 1664839680 2 181 14 :=
  scan_sound 1680979495 1664839680 2 181 [(9741505634891,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(6552148837235,0),(3,0),(95,0),(811436377571,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1680979495 1664839680 2 := block (n:=62) (join z_1_1_2_1_12_85 z_1_1_2_1_12_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_85 : safe 1680979495 1664839680 3 85 48 :=
  scan_sound 1680979495 1664839680 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(157785220039393,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(602754182796173,0),(3,0),(735664319277193,0),(7,0),(3,0),(115,0),(244350649255361,0),(3,0),(11,0),(5,0),(3,0),(258920691717151,0),(1235,0),(3,0),(5,0),(969456447001943,0),(3,0),(7,0),(841180802899817,0),(3,0),(456996374205733,0),(13,0),(3,0),(1281781310105287,0),(5,0),(3,0),(1286168938343641,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_181 : safe 1680979495 1664839680 3 181 14 :=
  scan_sound 1680979495 1664839680 3 181 [(65,0),(3,0),(5,0),(11,0),(3,0),(8613113642317,0),(1756807811661107,0),(3,0),(852350030351983,0),(1732043711172101,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1680979495 1664839680 3 := block (n:=62) (join z_1_1_2_1_13_85 z_1_1_2_1_13_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_85 : safe 1680979495 1664839680 4 85 48 :=
  scan_sound 1680979495 1664839680 4 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(15553611511287011,0),(155,0),(3,0),(4110037133202611,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(17632432147478003,0),(3,0),(78991883486448899,0),(7,0),(3,0),(65482459534361363,0),(13095673931989091,0),(3,0),(11,0),(5,0),(3,0),(159915896342507747,0),(96741846967473299,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(60597221578668371,0),(13,0),(3,0),(203614118103527363,0),(5,0),(3,0),(193682682850617923,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_181 : safe 1680979495 1664839680 4 181 1 :=
  scan_sound 1680979495 1664839680 4 181 [(2723519840472419,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1680979495 1664839680 4 := block (n:=49) (join z_1_1_2_1_14_85 z_1_1_2_1_14_181) (by decide)
private lemma b_1_1_2_1_15 : barrier 1680979495 1664839680 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_16 : barrier 1680979495 1664839680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1680979495 1664839680 [] := by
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

private lemma row_1_1_2_1 : certified 20252765 19819520 [83] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 148167611148345 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 627835715 615024480 [83] := branch (takeCase (fun _ => quick 2007746093 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2813583618819271 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [83] := branch (takeCase (fun _ => quick 3129478435949 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [83] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 83] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_85 : safe 38662528385 38294323200 1 85 48 :=
  scan_sound 38662528385 38294323200 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(341925151439,0),(185706184057,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(242246095099,0),(3,0),(348738338903,0),(7,0),(3,0),(115,0),(113116862767,0),(3,0),(11,0),(5,0),(3,0),(1123280293937,0),(95,0),(3,0),(5,0),(1047408136969,0),(3,0),(7,0),(971921533111,0),(3,0),(413897294579,0),(13,0),(3,0),(1059887128121,0),(5,0),(3,0),(1107024579047,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_181 : safe 38662528385 38294323200 1 181 15 :=
  scan_sound 38662528385 38294323200 1 181 [(65,0),(3,0),(5,0),(11,0),(3,0),(510094303163,0),(460363126981,0),(3,0),(716859898049,0),(375359304787,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 38662528385 38294323200 1 := block (n:=63) (join z_1_1_3_1_11_85 z_1_1_3_1_11_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_85 : safe 38662528385 38294323200 2 85 48 :=
  scan_sound 38662528385 38294323200 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(65588145144253,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(121875068531077,0),(3,0),(46337623904413,0),(7,0),(3,0),(82571873526517,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(55805207198773,0),(3,0),(5,0),(10643566027357,0),(3,0),(7,0),(95,0),(3,0),(28060293351637,0),(13,0),(3,0),(7237644216637,0),(5,0),(3,0),(31379204555773,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_181 : safe 38662528385 38294323200 2 181 15 :=
  scan_sound 38662528385 38294323200 2 181 [(28971823680493,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(253930455110917,0),(3,0),(95,0),(94158043773973,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 38662528385 38294323200 2 := block (n:=63) (join z_1_1_3_1_12_85 z_1_1_3_1_12_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_85 : safe 38662528385 38294323200 3 85 48 :=
  scan_sound 38662528385 38294323200 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(2363979990529991,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11488593722428411,0),(3,0),(10622493543948383,0),(7,0),(3,0),(115,0),(4954338861873127,0),(3,0),(11,0),(5,0),(3,0),(2993533134260537,0),(1235,0),(3,0),(5,0),(19035490314575041,0),(3,0),(7,0),(14081875430526079,0),(3,0),(26341861012962851,0),(13,0),(3,0),(37178083699707089,0),(5,0),(3,0),(15048244002791567,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_181 : safe 38662528385 38294323200 3 181 15 :=
  scan_sound 38662528385 38294323200 3 181 [(65,0),(3,0),(5,0),(11,0),(3,0),(12725182425237563,0),(51230539556266309,0),(3,0),(52039516140536681,0),(45608167533803587,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 38662528385 38294323200 3 := block (n:=63) (join z_1_1_3_1_13_85 z_1_1_3_1_13_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_85 : safe 38662528385 38294323200 4 85 7 :=
  scan_sound 38662528385 38294323200 4 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 38662528385 38294323200 4 := block (n:=7) z_1_1_3_1_14_85 (by decide)
private lemma b_1_1_3_1_15 : barrier 38662528385 38294323200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 38662528385 38294323200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 38662528385 38294323200 [] := by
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

private lemma row_1_1_3_1 : certified 465813595 455884800 [83] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2010950495573039 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [83] := branch (takeCase (fun _ => quick 111573190363 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [83] := branch (takeCase (fun _ => quick 64062488646043 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 430188637067995 421457747558400 [83] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 83] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [83] := branch (takeCase (fun _ => quick 53483699651 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [83] := branch (takeCase (fun _ => quick 4367408857181 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 319172214598835 312695516117600 [83] := branch (takeCase (fun _ => quick 140990315638301 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 83] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 83] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [83] := branch (takeCase (fun _ => quick 70772666109587 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [83] := branch (takeCase (fun _ => quick 1218206584158989 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 83] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [83] := branch (takeCase (fun _ => quick 1999986715252453 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 83] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 83] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 83] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_85 : safe 1388635235 1376428032 1 85 48 :=
  scan_sound 1388635235 1376428032 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(73568304125,0),(7,0),(3,0),(23,0),(19782747973,0),(3,0),(11,0),(5,0),(3,0),(6150334427,0),(19,0),(3,0),(5,0),(183562731811,0),(3,0),(7,0),(170219233309,0),(3,0),(109931112881,0),(13,0),(3,0),(95807197235,0),(5,0),(3,0),(39353393453,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_181 : safe 1388635235 1376428032 1 181 24 :=
  scan_sound 1388635235 1376428032 1 181 [(13,0),(3,0),(5,0),(11,0),(3,0),(177752212553,0),(163443919159,0),(3,0),(240754598411,0),(37528629457,0),(3,0),(7,0),(5,0),(3,0),(11,0),(78631100749,0),(3,0),(5,0),(7,0),(3,0),(13,0),(101681498473,0),(3,0),(19,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1388635235 1376428032 1 := block (n:=72) (join z_1_2_1_1_11_85 z_1_2_1_1_11_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_85 : safe 1388635235 1376428032 2 85 48 :=
  scan_sound 1388635235 1376428032 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(19519057086847,0),(7,0),(3,0),(9329945537863,0),(13,0),(3,0),(11,0),(5,0),(3,0),(31,0),(8851547935495,0),(3,0),(5,0),(3349378596031,0),(3,0),(7,0),(19,0),(3,0),(11118751577575,0),(13,0),(3,0),(24594211844191,0),(5,0),(3,0),(35285436892831,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_181 : safe 1388635235 1376428032 2 181 24 :=
  scan_sound 1388635235 1376428032 2 181 [(44738907824623,0),(3,0),(5,0),(11,0),(3,0),(403,0),(8403804491767,0),(3,0),(19,0),(45052013001127,0),(3,0),(7,0),(5,0),(3,0),(11,0),(403,0),(3,0),(5,0),(7,0),(3,0),(13,0),(51994487887543,0),(3,0),(2565390908863,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1388635235 1376428032 2 := block (n:=72) (join z_1_2_1_1_12_85 z_1_2_1_1_12_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_85 : safe 1388635235 1376428032 3 85 48 :=
  scan_sound 1388635235 1376428032 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(203149303261781,0),(7,0),(3,0),(115,0),(681466381687597,0),(3,0),(11,0),(5,0),(3,0),(265199647222067,0),(247,0),(3,0),(5,0),(305120441331211,0),(3,0),(7,0),(892472419354549,0),(3,0),(840820850034881,0),(13,0),(3,0),(512990153824955,0),(5,0),(3,0),(1385681561665637,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_181 : safe 1388635235 1376428032 3 181 24 :=
  scan_sound 1388635235 1376428032 3 181 [(13,0),(3,0),(5,0),(11,0),(3,0),(4393983500689865,0),(1155024630171319,0),(3,0),(1529982925716803,0),(1128835010166817,0),(3,0),(7,0),(5,0),(3,0),(11,0),(8397371217249733,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2554346705530153,0),(3,0),(95,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1388635235 1376428032 3 := block (n:=72) (join z_1_2_1_1_13_85 z_1_2_1_1_13_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_85 : safe 1388635235 1376428032 4 85 48 :=
  scan_sound 1388635235 1376428032 4 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(1369616632504903,0),(7,0),(3,0),(307061724758525719,0),(148366863512613415,0),(3,0),(11,0),(5,0),(3,0),(433138514942142631,0),(98636106993707671,0),(3,0),(5,0),(31,0),(3,0),(7,0),(31,0),(3,0),(807070949604585559,0),(13,0),(3,0),(1128087011797544455,0),(5,0),(3,0),(82783592876881543,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_181 : safe 1388635235 1376428032 4 181 4 :=
  scan_sound 1388635235 1376428032 4 181 [(169057461485271847,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1388635235 1376428032 4 := block (n:=52) (join z_1_2_1_1_14_85 z_1_2_1_1_14_181) (by decide)
private lemma b_1_2_1_1_15 : barrier 1388635235 1376428032 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_1_16 : barrier 1388635235 1376428032 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1388635235 1376428032 [] := by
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

private lemma row_1_2_1_1 : certified 16730545 16386048 [83] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 480921203787845 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [83] := branch (takeCase (fun _ => quick 33166083241 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 16024883117426459 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 247 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [83] := branch (takeCase (fun _ => quick 6346980405481 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [83] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_6 : certified 478981299117295 469607307720768 [83] := branch (takeCase (fun _ => quick 15227562340706857 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 83] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [83] := branch (takeCase (fun _ => quick 20850260129 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 14997919620684547 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [83] := branch (takeCase (fun _ => quick 911940964895 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 247 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [83] := branch (takeCase (fun _ => quick 69046026727679 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 355373221925735 349049517320448 [83] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 83] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [83] := branch (takeCase (fun _ => quick 2679432199 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [83] := branch (takeCase (fun _ => quick 1360557890329 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [83] := branch (takeCase (fun _ => quick 1951408028227417 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 83] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [83] := branch (takeCase (fun _ => quick 8729415595409 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [83] := branch (takeCase (fun _ => quick 47268761833871 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 83] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 247 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 83] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [83] := branch (takeCase (fun _ => quick 5702768496519041 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 83] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 83] := branch (capEnd (by decide))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [31, 83] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 83] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_85 : safe 26384069465 26155745280 1 85 48 :=
  scan_sound 26384069465 26155745280 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(462703673587,0),(3,0),(227349624239,0),(7,0),(3,0),(115,0),(680476800583,0),(3,0),(11,0),(5,0),(3,0),(619710611993,0),(95,0),(3,0),(5,0),(481444215985,0),(3,0),(7,0),(280407475471,0),(3,0),(252390641579,0),(13,0),(3,0),(859945186145,0),(5,0),(3,0),(932294721983,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_181 : safe 26384069465 26155745280 1 181 25 :=
  scan_sound 26384069465 26155745280 1 181 [(11765,0),(3,0),(5,0),(11,0),(3,0),(30711975347,0),(946793455309,0),(3,0),(198501057833,0),(636185464843,0),(3,0),(7,0),(5,0),(3,0),(11,0),(738542978335,0),(3,0),(5,0),(7,0),(3,0),(13,0),(650101807123,0),(3,0),(95,0),(115,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 26384069465 26155745280 1 := block (n:=73) (join z_1_3_1_1_11_85 z_1_3_1_1_11_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_85 : safe 26384069465 26155745280 2 85 48 :=
  scan_sound 26384069465 26155745280 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(26820696475021,0),(3,0),(22567674615397,0),(7,0),(3,0),(26464844721277,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(4664325539773,0),(3,0),(5,0),(33477022735909,0),(3,0),(7,0),(95,0),(3,0),(89217160934749,0),(13,0),(3,0),(3349277634565,0),(5,0),(3,0),(160141932308677,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_181 : safe 26384069465 26155745280 2 181 25 :=
  scan_sound 26384069465 26155745280 2 181 [(905,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(182998874903821,0),(3,0),(95,0),(52462342568605,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(9442207042381,0),(3,0),(197124492794149,0),(62953373403349,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 26384069465 26155745280 2 := block (n:=73) (join z_1_3_1_1_12_85 z_1_3_1_1_12_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_85 : safe 26384069465 26155745280 3 85 48 :=
  scan_sound 26384069465 26155745280 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7168063719928819,0),(3,0),(7074422657321207,0),(7,0),(3,0),(115,0),(6155036488900543,0),(3,0),(11,0),(5,0),(3,0),(7121912377693793,0),(1235,0),(3,0),(5,0),(8066329005771049,0),(3,0),(7,0),(10314994085831191,0),(3,0),(2114723298293339,0),(13,0),(3,0),(25896053450186681,0),(5,0),(3,0),(12917962788535463,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_181 : safe 26384069465 26155745280 3 181 25 :=
  scan_sound 26384069465 26155745280 3 181 [(11765,0),(3,0),(5,0),(11,0),(3,0),(29868885181606451,0),(312516963425101,0),(3,0),(18462494167913489,0),(10578751529586043,0),(3,0),(7,0),(5,0),(3,0),(11,0),(686042506825159,0),(3,0),(5,0),(7,0),(3,0),(13,0),(49982072247688531,0),(3,0),(95,0),(1495,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 26384069465 26155745280 3 := block (n:=73) (join z_1_3_1_1_13_85 z_1_3_1_1_13_181) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_85 : safe 26384069465 26155745280 4 85 10 :=
  scan_sound 26384069465 26155745280 4 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 26384069465 26155745280 4 := block (n:=10) z_1_3_1_1_14_85 (by decide)
private lemma b_1_3_1_1_15 : barrier 26384069465 26155745280 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 26384069465 26155745280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 26384069465 26155745280 [] := by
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

private lemma row_1_3_1_1 : certified 317880355 311377920 [83] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1834347903199559 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [83] := branch (takeCase (fun _ => quick 55214115283 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [83] := branch (takeCase (fun _ => quick 117633797470867 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [83] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 83] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [83] := branch (takeCase (fun _ => quick 117298810619 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [83] := branch (takeCase (fun _ => quick 1344850459301 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [83] := branch (takeCase (fun _ => quick 302990743214309 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 83] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [83] := branch (takeCase (fun _ => quick 464389149373 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [83] := branch (takeCase (fun _ => quick 62606047883683 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 83] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [83] := branch (takeCase (fun _ => quick 49136027399243 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [83] := branch (takeCase (fun _ => quick 312196538578517 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 83] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 83] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 83] := branch (capEnd (by decide))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [31, 83] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 83] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [83] := branch (takeCase (fun _ => quick 351218153695 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [83] := branch (takeCase (fun _ => quick 2544236654401 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 247 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [83] := branch (takeCase (fun _ => quick 192629939963521 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 83] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [83] := branch (takeCase (fun _ => quick 6529804096121 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [83] := branch (takeCase (fun _ => quick 78334990250087 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 83] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [83] := branch (takeCase (fun _ => quick 33072644004847 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [83] := branch (takeCase (fun _ => quick 776262657240625 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 83] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [83] := branch (takeCase (fun _ => quick 2616041916883433 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 83] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [31, 83] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 83] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [83] := branch (takeCase (fun _ => quick 1746095338885 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [83] := branch (takeCase (fun _ => quick 33574573830619 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 83] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [83] := branch (takeCase (fun _ => quick 7985550900419 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [83] := branch (takeCase (fun _ => quick 678134359152605 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 83] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [83] := branch (takeCase (fun _ => quick 811426765506613 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 83] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 83] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 83] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [83] := branch (takeCase (fun _ => quick 94319441532679 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [83] := branch (takeCase (fun _ => quick 1083443072060953 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 83] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [83] := branch (takeCase (fun _ => quick 905344097368721 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 83] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 83] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 83] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [83] := branch (takeCase (fun _ => quick 25281432433597 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 83] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 83] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 83] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 83] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 83] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 83] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 83] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 83] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 83] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 83] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_85 : safe 950118845 944455680 1 85 48 :=
  scan_sound 950118845 944455680 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(7282277615,0),(13,0),(3,0),(24390227885,0),(5,0),(3,0),(26890408691,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_181 : safe 950118845 944455680 1 181 48 :=
  scan_sound 950118845 944455680 1 181 [(65,0),(3,0),(5,0),(11,0),(3,0),(26708132183,0),(28760695081,0),(3,0),(2911333589,0),(17676331471,0),(3,0),(7,0),(5,0),(3,0),(11,0),(35918243539,0),(3,0),(5,0),(7,0),(3,0),(13,0),(24664535095,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(43423079591,0),(24295878265,0),(3,0),(5,0),(13,0),(3,0),(21723469163,0),(11,0),(3,0),(41444562665,0),(7,0),(3,0),(48492817295,0),(5,0),(3,0),(26046131021,0),(46001831815,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_277 : safe 950118845 944455680 1 277 30 :=
  scan_sound 950118845 944455680 1 277 [(8360521861,0),(3,0),(44321734481,0),(51257120587,0),(3,0),(7,0),(17,0),(3,0),(23645762165,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(12764803699,0),(3,0),(65,0),(19662971953,0),(3,0),(48730524701,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(415,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 950118845 944455680 1 := block (n:=126) (join z_2_1_1_1_11_85 (join z_2_1_1_1_11_181 z_2_1_1_1_11_277)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_85 : safe 950118845 944455680 2 85 48 :=
  scan_sound 950118845 944455680 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(3524065628929,0),(5,0),(3,0),(5605551670465,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_181 : safe 950118845 944455680 2 181 48 :=
  scan_sound 950118845 944455680 2 181 [(4153868245873,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(5825233572457,0),(3,0),(95,0),(2643331716793,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(3017140814761,0),(3,0),(6406192390561,0),(498517729681,0),(3,0),(3600492930649,0),(5,0),(3,0),(95,0),(3314191091209,0),(3,0),(5,0),(13,0),(3,0),(4902707819089,0),(11,0),(3,0),(8866412047849,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(2986153159177,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_277 : safe 950118845 944455680 2 277 30 :=
  scan_sound 950118845 944455680 2 277 [(95,0),(3,0),(7038748974841,0),(9095471535505,0),(3,0),(7,0),(17,0),(3,0),(4042806801169,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(15024395160001,0),(3,0),(95,0),(166290641593,0),(3,0),(10863232902241,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(4101087399793,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 950118845 944455680 2 := block (n:=126) (join z_2_1_1_1_12_85 (join z_2_1_1_1_12_181 z_2_1_1_1_12_277)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_85 : safe 950118845 944455680 3 85 48 :=
  scan_sound 950118845 944455680 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(711671701742117,0),(5,0),(3,0),(1032640398636731,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_181 : safe 950118845 944455680 3 181 48 :=
  scan_sound 950118845 944455680 3 181 [(65,0),(3,0),(5,0),(11,0),(3,0),(57599171138519,0),(1184793409475497,0),(3,0),(9258010940573,0),(60354509958271,0),(3,0),(7,0),(5,0),(3,0),(11,0),(350492793064795,0),(3,0),(5,0),(7,0),(3,0),(13,0),(966296774878327,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(2567860366399129,0),(3,0),(5,0),(13,0),(3,0),(621993517166627,0),(11,0),(3,0),(2902763744363753,0),(7,0),(3,0),(1185776754959807,0),(5,0),(3,0),(316129499936261,0),(2999761928860519,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_277 : safe 950118845 944455680 3 277 30 :=
  scan_sound 950118845 944455680 3 277 [(2140152312809773,0),(3,0),(65,0),(2527097191946947,0),(3,0),(7,0),(17,0),(3,0),(1039628098409597,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(1684752725794177,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(415,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 950118845 944455680 3 := block (n:=126) (join z_2_1_1_1_13_85 (join z_2_1_1_1_13_181 z_2_1_1_1_13_277)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_85 : safe 950118845 944455680 4 85 48 :=
  scan_sound 950118845 944455680 4 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(126761710002110041,0),(5,0),(3,0),(189970327989773785,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_181 : safe 950118845 944455680 4 181 12 :=
  scan_sound 950118845 944455680 4 181 [(125050784287098169,0),(3,0),(5,0),(11,0),(3,0),(237308194940689129,0),(245038765169632489,0),(3,0),(20010136232448505,0),(167163049763122825,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 950118845 944455680 4 := block (n:=60) (join z_2_1_1_1_14_85 z_2_1_1_1_14_181) (by decide)
private lemma b_2_1_1_1_15 : barrier 950118845 944455680 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_16 : barrier 950118845 944455680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 950118845 944455680 [] := by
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

private lemma row_2_1_1_1 : certified 11447215 11243520 [83] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 33030947365595 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_85 : safe 29453684195 29307640320 1 85 48 :=
  scan_sound 29453684195 29307640320 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_181 : safe 29453684195 29307640320 1 181 48 :=
  scan_sound 29453684195 29307640320 1 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(457355881165,0),(3,0),(5,0),(7,0),(3,0),(13,0),(987355753705,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(158424117881,0),(873821050471,0),(3,0),(5,0),(13,0),(3,0),(131794252085,0),(11,0),(3,0),(653791658999,0),(7,0),(3,0),(276085560977,0),(5,0),(3,0),(896435529491,0),(1391445447577,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_277 : safe 29453684195 29307640320 1 277 48 :=
  scan_sound 29453684195 29307640320 1 277 [(971101584091,0),(3,0),(204457619087,0),(626575405909,0),(3,0),(7,0),(17,0),(3,0),(195243709163,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(32374737709,0),(3,0),(65,0),(1036378846639,0),(3,0),(476903547971,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(137365,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(898648950677,0),(1398363093091,0),(3,0),(978420885335,0),(5,0),(3,0),(883305184241,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_373 : safe 29453684195 29307640320 1 373 15 :=
  scan_sound 29453684195 29307640320 1 373 [(557326668091,0),(3,0),(13,0),(95,0),(3,0),(1964754218633,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(1505093359507,0),(3,0),(2029866763271,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 29453684195 29307640320 1 := block (n:=159) (join (join z_2_1_1_2_11_85 z_2_1_1_2_11_181) (join z_2_1_1_2_11_277 z_2_1_1_2_11_373)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_85 : safe 29453684195 29307640320 2 85 48 :=
  scan_sound 29453684195 29307640320 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_181 : safe 29453684195 29307640320 2 181 48 :=
  scan_sound 29453684195 29307640320 2 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(123446000702263,0),(3,0),(230376733800511,0),(128782515316303,0),(3,0),(196698692829319,0),(5,0),(3,0),(95,0),(316148425373911,0),(3,0),(5,0),(13,0),(3,0),(321343108170127,0),(11,0),(3,0),(266425484269303,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(138435582679,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_277 : safe 29453684195 29307640320 2 277 48 :=
  scan_sound 29453684195 29307640320 2 277 [(95,0),(3,0),(412579586989543,0),(253577593215055,0),(3,0),(7,0),(17,0),(3,0),(391420927194319,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(540095086364191,0),(3,0),(95,0),(220742933561383,0),(3,0),(557258142381439,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(442377314893207,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(486555871776487,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_373 : safe 29453684195 29307640320 2 373 15 :=
  scan_sound 29453684195 29307640320 2 373 [(65,0),(3,0),(13,0),(706107483625615,0),(3,0),(709483048173559,0),(5,0),(3,0),(822137767891087,0),(17,0),(3,0),(5,0),(155,0),(3,0),(584533991261719,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 29453684195 29307640320 2 := block (n:=159) (join (join z_2_1_1_2_12_85 z_2_1_1_2_12_181) (join z_2_1_1_2_12_277 z_2_1_1_2_12_373)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_85 : safe 29453684195 29307640320 3 85 48 :=
  scan_sound 29453684195 29307640320 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_181 : safe 29453684195 29307640320 3 181 48 :=
  scan_sound 29453684195 29307640320 3 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(17929968773430085,0),(3,0),(5,0),(7,0),(3,0),(13,0),(23800504248004777,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(35205701565930055,0),(3,0),(5,0),(13,0),(3,0),(30100066543771517,0),(11,0),(3,0),(66551075085251063,0),(7,0),(3,0),(95586455925737057,0),(5,0),(3,0),(6587631634412891,0),(10758710666167225,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_277 : safe 29453684195 29307640320 3 277 25 :=
  scan_sound 29453684195 29307640320 3 277 [(123423450565733683,0),(3,0),(65,0),(43357703937867997,0),(3,0),(7,0),(17,0),(3,0),(121958008715554787,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(163136896558925407,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 29453684195 29307640320 3 := block (n:=121) (join z_2_1_1_2_13_85 (join z_2_1_1_2_13_181 z_2_1_1_2_13_277)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_85 : safe 29453684195 29307640320 4 85 9 :=
  scan_sound 29453684195 29307640320 4 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 29453684195 29307640320 4 := block (n:=9) z_2_1_1_2_14_85 (by decide)
private lemma b_2_1_1_2_15 : barrier 29453684195 29307640320 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 29453684195 29307640320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 29453684195 29307640320 [] := by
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

private lemma row_2_1_1_2 : certified 354863665 348900480 [83] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1309406675680325 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [83] := branch (takeCase (fun _ => quick 2444158906039 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [83] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 327724046764465 322227736456320 [83] := branch (takeCase (fun _ => quick 393755455304311 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 83] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_85 : safe 21852733435 21761832960 1 85 48 :=
  scan_sound 21852733435 21761832960 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_181 : safe 21852733435 21761832960 1 181 48 :=
  scan_sound 21852733435 21761832960 1 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(131980484591,0),(3,0),(5,0),(13,0),(3,0),(641827485133,0),(11,0),(3,0),(1047109058815,0),(7,0),(3,0),(672515875657,0),(5,0),(3,0),(1047384017467,0),(593689244177,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_277 : safe 21852733435 21761832960 1 277 48 :=
  scan_sound 21852733435 21761832960 1 277 [(1208418814403,0),(3,0),(394966369495,0),(73852530413,0),(3,0),(7,0),(17,0),(3,0),(475582152019,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1043973201413,0),(3,0),(65,0),(1134118916855,0),(3,0),(151743082987,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(415,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(1148197533997,0),(1339806172427,0),(3,0),(1392634584415,0),(5,0),(3,0),(1042313557417,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_373 : safe 21852733435 21761832960 1 373 48 :=
  scan_sound 21852733435 21761832960 1 373 [(565831534883,0),(3,0),(13,0),(95,0),(3,0),(695538254209,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(390880302779,0),(3,0),(244796702863,0),(13,0),(3,0),(11,0),(1416211631447,0),(3,0),(7,0),(5,0),(3,0),(1702035506677,0),(1190109118931,0),(3,0),(5,0),(7,0),(3,0),(1851200326321,0),(155,0),(3,0),(19,0),(1216025908217,0),(3,0),(946890720397,0),(5,0),(3,0),(566428488127,0),(11,0),(3,0),(5,0),(1547938191239,0),(3,0),(581820271867,0),(1260083921,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_469 : safe 21852733435 21761832960 1 469 6 :=
  scan_sound 21852733435 21761832960 1 469 [(7,0),(3,0),(11,0),(5,0),(3,0),(1199890646497,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 21852733435 21761832960 1 := block (n:=198) (join (join z_2_1_2_1_11_85 z_2_1_2_1_11_181) (join z_2_1_2_1_11_277 (join z_2_1_2_1_11_373 z_2_1_2_1_11_469))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_85 : safe 21852733435 21761832960 2 85 48 :=
  scan_sound 21852733435 21761832960 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_181 : safe 21852733435 21761832960 2 181 48 :=
  scan_sound 21852733435 21761832960 2 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(206806966535903,0),(3,0),(5,0),(13,0),(3,0),(110515075168727,0),(11,0),(3,0),(140041604934143,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(67453096387295,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_277 : safe 21852733435 21761832960 2 277 48 :=
  scan_sound 21852733435 21761832960 2 277 [(95,0),(3,0),(317270637800303,0),(66430555291799,0),(3,0),(7,0),(17,0),(3,0),(152575096661783,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(130986611389415,0),(3,0),(95,0),(387513537635759,0),(3,0),(163015390007879,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(392019644742071,0),(3,0),(5,0),(481466330879903,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(371920230153839,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_373 : safe 21852733435 21761832960 2 373 48 :=
  scan_sound 21852733435 21761832960 2 373 [(65,0),(3,0),(13,0),(597080970845399,0),(3,0),(158644203275519,0),(5,0),(3,0),(480451130479319,0),(17,0),(3,0),(5,0),(155,0),(3,0),(698307287609375,0),(13,0),(3,0),(11,0),(479913993725039,0),(3,0),(7,0),(5,0),(3,0),(65,0),(307414449110039,0),(3,0),(5,0),(7,0),(3,0),(162087830677919,0),(604867073058911,0),(3,0),(19,0),(155,0),(3,0),(663883449109079,0),(5,0),(3,0),(717334128333695,0),(11,0),(3,0),(5,0),(718213703194319,0),(3,0),(378535884114407,0),(95,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_469 : safe 21852733435 21761832960 2 469 6 :=
  scan_sound 21852733435 21761832960 2 469 [(7,0),(3,0),(11,0),(5,0),(3,0),(196247270893631,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 21852733435 21761832960 2 := block (n:=198) (join (join z_2_1_2_1_12_85 z_2_1_2_1_12_181) (join z_2_1_2_1_12_277 (join z_2_1_2_1_12_373 z_2_1_2_1_12_469))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_85 : safe 21852733435 21761832960 3 85 48 :=
  scan_sound 21852733435 21761832960 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_181 : safe 21852733435 21761832960 3 181 48 :=
  scan_sound 21852733435 21761832960 3 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(57579455562079439,0),(3,0),(5,0),(13,0),(3,0),(60630437987658709,0),(11,0),(3,0),(33504540938093311,0),(7,0),(3,0),(51216444629887129,0),(5,0),(3,0),(72513465806622787,0),(37829562146531633,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_277 : safe 21852733435 21761832960 3 277 38 :=
  scan_sound 21852733435 21761832960 3 277 [(49458361656805211,0),(3,0),(65,0),(55823423336127029,0),(3,0),(7,0),(17,0),(3,0),(51245008427366539,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(109099037826045479,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(415,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(91330529308837621,0),(167107096729803827,0),(3,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 21852733435 21761832960 3 := block (n:=134) (join z_2_1_2_1_13_85 (join z_2_1_2_1_13_181 z_2_1_2_1_13_277)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_85 : safe 21852733435 21761832960 4 85 12 :=
  scan_sound 21852733435 21761832960 4 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 21852733435 21761832960 4 := block (n:=12) z_2_1_2_1_14_85 (by decide)
private lemma b_2_1_2_1_15 : barrier 21852733435 21761832960 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 21852733435 21761832960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 21852733435 21761832960 [] := by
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

private lemma row_2_1_2_1 : certified 263285945 259069440 [83] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2213717644200925 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [83] := branch (takeCase (fun _ => quick 119942286881 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [83] := branch (takeCase (fun _ => quick 34394808234593 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [83] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 83] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [83] := branch (takeCase (fun _ => quick 26816940121 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [83] := branch (takeCase (fun _ => quick 1270030698631 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [83] := branch (takeCase (fun _ => quick 966228003991111 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 83] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [83] := branch (takeCase (fun _ => quick 425142716687 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [83] := branch (takeCase (fun _ => quick 32502992188241 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 83] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [83] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 16055 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [83] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 83] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [83] := branch (takeCase (fun _ => quick 957269814319391 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 83] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [31, 83] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 83] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_85 : safe 18052258055 17991880704 1 85 48 :=
  scan_sound 18052258055 17991880704 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_181 : safe 18052258055 17991880704 1 181 48 :=
  scan_sound 18052258055 17991880704 1 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_277 : safe 18052258055 17991880704 1 277 48 :=
  scan_sound 18052258055 17991880704 1 277 [(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(3979007463457,0),(3,0),(13,0),(14302010155,0),(3,0),(2485876762895,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(83,0),(3,0),(5,0),(169,0),(3,0),(11,0),(7,0),(3,0),(1814888620073,0),(964695170479,0),(3,0),(2636335921523,0),(5,0),(3,0),(172542050549,0),(19,0),(3,0),(5,0),(23,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_373 : safe 18052258055 17991880704 1 373 48 :=
  scan_sound 18052258055 17991880704 1 373 [(5801624628199,0),(3,0),(13,0),(95,0),(3,0),(3390685400045,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(1391801509279,0),(3,0),(2147396392163,0),(13,0),(3,0),(11,0),(664195495435,0),(3,0),(7,0),(5,0),(3,0),(332820091217,0),(6515659521751,0),(3,0),(5,0),(7,0),(3,0),(3918757197149,0),(31,0),(3,0),(19,0),(1183071004933,0),(3,0),(6107118835721,0),(5,0),(3,0),(293031568979,0),(11,0),(3,0),(5,0),(3559668333691,0),(3,0),(6328099921631,0),(3334552539901,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_469 : safe 18052258055 17991880704 1 469 48 :=
  scan_sound 18052258055 17991880704 1 469 [(7,0),(3,0),(11,0),(5,0),(3,0),(533175986381,0),(13,0),(3,0),(5,0),(4459430174581,0),(3,0),(3588072337145,0),(17,0),(3,0),(7,0),(1642085719009,0),(3,0),(7256944898117,0),(5,0),(3,0),(384043879631,0),(7,0),(3,0),(5,0),(11,0),(3,0),(8136916394939,0),(3550448532889,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(3709347410287,0),(3,0),(5,0),(8363586868177,0),(3,0),(19,0),(7,0),(3,0),(31,0),(13,0),(3,0),(2647932138785,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_565 : safe 18052258055 17991880704 1 565 17 :=
  scan_sound 18052258055 17991880704 1 565 [(5,0),(3,0),(95,0),(13,0),(3,0),(5,0),(8080219364563,0),(3,0),(7,0),(11,0),(3,0),(1365262168793,0),(19,0),(3,0),(9999747980963,0),(5,0),(3,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 18052258055 17991880704 1 := block (n:=257) (join (join z_2_2_1_1_11_85 (join z_2_2_1_1_11_181 z_2_2_1_1_11_277)) (join z_2_2_1_1_11_373 (join z_2_2_1_1_11_469 z_2_2_1_1_11_565))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_85 : safe 18052258055 17991880704 2 85 48 :=
  scan_sound 18052258055 17991880704 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_181 : safe 18052258055 17991880704 2 181 48 :=
  scan_sound 18052258055 17991880704 2 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_277 : safe 18052258055 17991880704 2 277 48 :=
  scan_sound 18052258055 17991880704 2 277 [(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(521109281730907,0),(3,0),(19,0),(966110523712387,0),(3,0),(1406138702643259,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1926868704520939,0),(3,0),(5,0),(1218305279395507,0),(3,0),(11,0),(7,0),(3,0),(13,0),(19,0),(3,0),(19,0),(5,0),(3,0),(372859505362243,0),(19,0),(3,0),(5,0),(13,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_373 : safe 18052258055 17991880704 2 373 48 :=
  scan_sound 18052258055 17991880704 2 373 [(13,0),(3,0),(13,0),(98217063110539,0),(3,0),(1246677165420691,0),(5,0),(3,0),(1319890026577291,0),(17,0),(3,0),(5,0),(31,0),(3,0),(9418428908851,0),(13,0),(3,0),(11,0),(1443198603596611,0),(3,0),(7,0),(5,0),(3,0),(13,0),(796477572939211,0),(3,0),(5,0),(7,0),(3,0),(1505607657052339,0),(254243667044467,0),(3,0),(19,0),(31,0),(3,0),(3075882155015947,0),(5,0),(3,0),(2187075238348051,0),(11,0),(3,0),(5,0),(1529741107842595,0),(3,0),(564009426343771,0),(19,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_469 : safe 18052258055 17991880704 2 469 48 :=
  scan_sound 18052258055 17991880704 2 469 [(7,0),(3,0),(11,0),(5,0),(3,0),(1190261343097555,0),(13,0),(3,0),(5,0),(3112785213370435,0),(3,0),(3442714288801195,0),(17,0),(3,0),(7,0),(4258766761585627,0),(3,0),(13,0),(5,0),(3,0),(4021140422872507,0),(7,0),(3,0),(5,0),(11,0),(3,0),(31,0),(13,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(2683479900244987,0),(3,0),(5,0),(1250641410178939,0),(3,0),(19,0),(7,0),(3,0),(3251636750112283,0),(13,0),(3,0),(31,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_565 : safe 18052258055 17991880704 2 565 17 :=
  scan_sound 18052258055 17991880704 2 565 [(5,0),(3,0),(3036385371544963,0),(3863905722154507,0),(3,0),(5,0),(19,0),(3,0),(7,0),(11,0),(3,0),(276801617504491,0),(19,0),(3,0),(6100535777079475,0),(5,0),(3,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 18052258055 17991880704 2 := block (n:=257) (join (join z_2_2_1_1_12_85 (join z_2_2_1_1_12_181 z_2_2_1_1_12_277)) (join z_2_2_1_1_12_373 (join z_2_2_1_1_12_469 z_2_2_1_1_12_565))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_85 : safe 18052258055 17991880704 3 85 48 :=
  scan_sound 18052258055 17991880704 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_181 : safe 18052258055 17991880704 3 181 48 :=
  scan_sound 18052258055 17991880704 3 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_277 : safe 18052258055 17991880704 3 277 46 :=
  scan_sound 18052258055 17991880704 3 277 [(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(7398019117754011,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(83,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(8943413934947921,0),(140646593731123639,0),(3,0),(639525948891443,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 18052258055 17991880704 3 := block (n:=142) (join z_2_2_1_1_13_85 (join z_2_2_1_1_13_181 z_2_2_1_1_13_277)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_85 : safe 18052258055 17991880704 4 85 15 :=
  scan_sound 18052258055 17991880704 4 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 18052258055 17991880704 4 := block (n:=15) z_2_2_1_1_14_85 (by decide)
private lemma b_2_2_1_1_15 : barrier 18052258055 17991880704 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 18052258055 17991880704 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 18052258055 17991880704 [] := by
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

private lemma row_2_2_1_1 : certified 217497085 214189056 [83] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2376783015894809 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [83] := branch (takeCase (fun _ => quick 525189989005 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 247 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [83] := branch (takeCase (fun _ => quick 35987879140813 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [83] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 83] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [83] := branch (takeCase (fun _ => quick 351865095653 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [83] := branch (takeCase (fun _ => quick 10674226343723 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 247 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [83] := branch (takeCase (fun _ => quick 2084017965460283 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 83] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [83] := branch (takeCase (fun _ => quick 1431963523939 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [83] := branch (takeCase (fun _ => quick 43837341786685 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 83] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [83] := branch (takeCase (fun _ => quick 92216900407445 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [83] := branch (takeCase (fun _ => quick 3736972183747547 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 83] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [83] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 83] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 83] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 83] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [83] := branch (takeCase (fun _ => quick 53202582145 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [83] := branch (takeCase (fun _ => quick 810541201759 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [83] := branch (takeCase (fun _ => quick 1766230928233759 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 83] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [83] := branch (takeCase (fun _ => quick 1423646408999 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [83] := branch (takeCase (fun _ => quick 6289385179001 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 83] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [83] := branch (takeCase (fun _ => quick 34174143496561 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [83] := branch (takeCase (fun _ => quick 689309476265071 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 83] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [83] := branch (takeCase (fun _ => quick 394445828081591 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 83] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 83] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 83] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [83] := branch (takeCase (fun _ => quick 4469645526427 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [83] := branch (takeCase (fun _ => quick 78404117619589 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 83] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [83] := branch (takeCase (fun _ => quick 18999820452125 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [83] := branch (takeCase (fun _ => quick 1679220356097875 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 83] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [83] := branch (takeCase (fun _ => quick 545243781034219 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 83] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 83] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 83] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [83] := branch (takeCase (fun _ => quick 10624602453337 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [83] := branch (takeCase (fun _ => quick 449497697742727 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 83] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [83] := branch (takeCase (fun _ => quick 500777550334991 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 83] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 83] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 83] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [83] := branch (takeCase (fun _ => quick 191587646204515 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 83] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 83] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 83] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 538544314671415 530430640865280 [83] := branch (takeCase (fun _ => quick 121810010367601 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 83] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 83] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 83] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 83] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 83] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 83] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 83] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 83] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_85 : safe 12351544985 12283084800 1 85 48 :=
  scan_sound 12351544985 12283084800 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_181 : safe 12351544985 12283084800 1 181 48 :=
  scan_sound 12351544985 12283084800 1 181 [(65,0),(3,0),(5,0),(11,0),(3,0),(92363966963,0),(154922467981,0),(3,0),(398486021609,0),(259502997067,0),(3,0),(7,0),(5,0),(3,0),(11,0),(39878978143,0),(3,0),(5,0),(7,0),(3,0),(13,0),(227167935571,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(229228310147,0),(117848547613,0),(3,0),(5,0),(13,0),(3,0),(160719754583,0),(11,0),(3,0),(590842421069,0),(7,0),(3,0),(252249020171,0),(5,0),(3,0),(75170875457,0),(538508788963,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_277 : safe 12351544985 12283084800 1 277 42 :=
  scan_sound 12351544985 12283084800 1 277 [(8170019929,0),(3,0),(356106512213,0),(151122953911,0),(3,0),(7,0),(17,0),(3,0),(698293156361,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(16461929599,0),(3,0),(65,0),(334596130741,0),(3,0),(583490889809,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(415,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(601688674679,0),(273263261617,0),(3,0),(440891233901,0),(5,0),(3,0),(395667410987,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 12351544985 12283084800 1 := block (n:=138) (join z_3_1_1_1_11_85 (join z_3_1_1_1_11_181 z_3_1_1_1_11_277)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_85 : safe 12351544985 12283084800 2 85 48 :=
  scan_sound 12351544985 12283084800 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_181 : safe 12351544985 12283084800 2 181 48 :=
  scan_sound 12351544985 12283084800 2 181 [(9843124276213,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(41917790595277,0),(3,0),(95,0),(56400723581533,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(109858891140877,0),(3,0),(42573797273317,0),(113513956197013,0),(3,0),(70373629141117,0),(5,0),(3,0),(95,0),(63998041678573,0),(3,0),(5,0),(13,0),(3,0),(24458816644693,0),(11,0),(3,0),(96147471372877,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(14668479878893,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_277 : safe 12351544985 12283084800 2 277 42 :=
  scan_sound 12351544985 12283084800 2 277 [(95,0),(3,0),(157919372096413,0),(57119083202197,0),(3,0),(7,0),(17,0),(3,0),(100560485464597,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(206755938733957,0),(3,0),(95,0),(2962556061277,0),(3,0),(91921309944997,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(232159043457013,0),(3,0),(5,0),(202844283703597,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(274692408093853,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 12351544985 12283084800 2 := block (n:=138) (join z_3_1_1_1_12_85 (join z_3_1_1_1_12_181 z_3_1_1_1_12_277)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_85 : safe 12351544985 12283084800 3 85 48 :=
  scan_sound 12351544985 12283084800 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_181 : safe 12351544985 12283084800 3 181 48 :=
  scan_sound 12351544985 12283084800 3 181 [(65,0),(3,0),(5,0),(11,0),(3,0),(15287610861373043,0),(9032920065728269,0),(3,0),(10656720683315921,0),(13305346491559867,0),(3,0),(7,0),(5,0),(3,0),(11,0),(11742708145602823,0),(3,0),(5,0),(7,0),(3,0),(13,0),(3146982889476499,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0),(1559078664389053,0),(3,0),(5,0),(13,0),(3,0),(29121969963807983,0),(11,0),(3,0),(33226567371343181,0),(7,0),(3,0),(20426098045894139,0),(5,0),(3,0),(37680198402430937,0),(45854914326491203,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_277 : safe 12351544985 12283084800 3 277 42 :=
  scan_sound 12351544985 12283084800 3 277 [(31045193865463201,0),(3,0),(65,0),(41986655495340559,0),(3,0),(7,0),(17,0),(3,0),(24577265011448369,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(62397011644203589,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(415,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(101879676462779471,0),(94332329333711017,0),(3,0),(53123985880966829,0),(5,0),(3,0),(65,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 12351544985 12283084800 3 := block (n:=138) (join z_3_1_1_1_13_85 (join z_3_1_1_1_13_181 z_3_1_1_1_13_277)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_85 : safe 12351544985 12283084800 4 85 19 :=
  scan_sound 12351544985 12283084800 4 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 12351544985 12283084800 4 := block (n:=19) z_3_1_1_1_14_85 (by decide)
private lemma b_3_1_1_1_15 : barrier 12351544985 12283084800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 12351544985 12283084800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 12351544985 12283084800 [] := by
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

private lemma row_3_1_1_1 : certified 148813795 146227200 [83] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 519671222795399 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [83] := branch (takeCase (fun _ => quick 25264971283 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [83] := branch (takeCase (fun _ => quick 27917914455763 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [83] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 83] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [83] := branch (takeCase (fun _ => quick 42939109691 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [83] := branch (takeCase (fun _ => quick 282410741861 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [83] := branch (takeCase (fun _ => quick 1522447716271781 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 83] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [83] := branch (takeCase (fun _ => quick 850766039677 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [83] := branch (takeCase (fun _ => quick 36003262173667 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 83] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [83] := branch (takeCase (fun _ => quick 17459415216779 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [83] := branch (takeCase (fun _ => quick 790697773895189 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 83] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [83] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 83] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 83] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 83] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_85 : safe 234679354715 233992765440 1 85 48 :=
  scan_sound 234679354715 233992765440 1 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_181 : safe 234679354715 233992765440 1 181 48 :=
  scan_sound 234679354715 233992765440 1 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_277 : safe 234679354715 233992765440 1 277 48 :=
  scan_sound 234679354715 233992765440 1 277 [(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(13683114130829,0),(790479292843,0),(3,0),(3032625225599,0),(5,0),(3,0),(7647456600713,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_373 : safe 234679354715 233992765440 1 373 48 :=
  scan_sound 234679354715 233992765440 1 373 [(11417968167619,0),(3,0),(13,0),(95,0),(3,0),(1927782179681,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(7818658522459,0),(3,0),(739790101679,0),(13,0),(3,0),(11,0),(78378512503,0),(3,0),(7,0),(5,0),(3,0),(7249307615573,0),(10362933288307,0),(3,0),(5,0),(7,0),(3,0),(14101782570641,0),(155,0),(3,0),(19,0),(18402277971673,0),(3,0),(15566804040941,0),(5,0),(3,0),(19406807115743,0),(11,0),(3,0),(5,0),(19002362602663,0),(3,0),(17265011110811,0),(4439393202865,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_469 : safe 234679354715 233992765440 1 469 48 :=
  scan_sound 234679354715 233992765440 1 469 [(7,0),(3,0),(11,0),(5,0),(3,0),(21078400080833,0),(13,0),(3,0),(5,0),(12810022427401,0),(3,0),(13727035065245,0),(17,0),(3,0),(7,0),(14522087686693,0),(3,0),(18480590056217,0),(5,0),(3,0),(16995045870923,0),(7,0),(3,0),(5,0),(11,0),(3,0),(11754700298471,0),(15383659365565,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(5552591731819,0),(3,0),(5,0),(8915594554837,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(16830272188517,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_565 : safe 234679354715 233992765440 1 565 48 :=
  scan_sound 234679354715 233992765440 1 565 [(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(5329438349407,0),(3,0),(7,0),(11,0),(3,0),(3480233459453,0),(19,0),(3,0),(1645209509231,0),(5,0),(3,0),(21496473609593,0),(6424327501111,0),(3,0),(5,0),(95,0),(3,0),(13,0),(16975659492403,0),(3,0),(24228831775559,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0),(13599688881049,0),(3,0),(5,0),(7,0),(3,0),(23580556746911,0),(115,0),(3,0),(18533745681833,0),(11,0),(3,0),(15655298211419,0),(5,0),(3,0),(11852674212293,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_661 : safe 234679354715 233992765440 1 661 12 :=
  scan_sound 234679354715 233992765440 1 661 [(11546356782307,0),(3,0),(5,0),(23,0),(3,0),(11,0),(26198080059583,0),(3,0),(17464016922227,0),(7,0),(3,0),(95,0)] (by decide)
private lemma b_3_2_1_1_11 : barrier 234679354715 233992765440 1 := block (n:=300) (join (join z_3_2_1_1_11_85 (join z_3_2_1_1_11_181 z_3_2_1_1_11_277)) (join (join z_3_2_1_1_11_373 z_3_2_1_1_11_469) (join z_3_2_1_1_11_565 z_3_2_1_1_11_661))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_85 : safe 234679354715 233992765440 2 85 48 :=
  scan_sound 234679354715 233992765440 2 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_181 : safe 234679354715 233992765440 2 181 48 :=
  scan_sound 234679354715 233992765440 2 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_277 : safe 234679354715 233992765440 2 277 48 :=
  scan_sound 234679354715 233992765440 2 277 [(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(2071494988011151,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_373 : safe 234679354715 233992765440 2 373 48 :=
  scan_sound 234679354715 233992765440 2 373 [(65,0),(3,0),(13,0),(2526876558223351,0),(3,0),(3007853612010271,0),(5,0),(3,0),(7067144328259063,0),(17,0),(3,0),(5,0),(155,0),(3,0),(1577078539360831,0),(13,0),(3,0),(11,0),(6745032511155343,0),(3,0),(7,0),(5,0),(3,0),(65,0),(6341385739355959,0),(3,0),(5,0),(7,0),(3,0),(6466522035022783,0),(5032208769981055,0),(3,0),(19,0),(155,0),(3,0),(7775500221242743,0),(5,0),(3,0),(4199284061491615,0),(11,0),(3,0),(5,0),(3419696030755567,0),(3,0),(4613071735309063,0),(95,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_469 : safe 234679354715 233992765440 2 469 48 :=
  scan_sound 234679354715 233992765440 2 469 [(7,0),(3,0),(11,0),(5,0),(3,0),(5459371715221087,0),(13,0),(3,0),(5,0),(758879256608143,0),(3,0),(11257679820449431,0),(17,0),(3,0),(7,0),(263442026748295,0),(3,0),(65,0),(5,0),(3,0),(5189914683779815,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11595934897074727,0),(3,0),(5,0),(11546818453300135,0),(3,0),(19,0),(7,0),(3,0),(250125903854791,0),(13,0),(3,0),(155,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_565 : safe 234679354715 233992765440 2 565 48 :=
  scan_sound 234679354715 233992765440 2 565 [(5,0),(3,0),(12061199679045583,0),(15233954393286775,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(14842861923481303,0),(19,0),(3,0),(9982202885895103,0),(5,0),(3,0),(4625966059312303,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(3384019385996983,0),(3,0),(9222520145431087,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0),(7378704547737199,0),(3,0),(5,0),(7,0),(3,0),(11173300630868767,0),(10472596066907623,0),(3,0),(857907750302287,0),(11,0),(3,0),(305045,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_661 : safe 234679354715 233992765440 2 661 12 :=
  scan_sound 234679354715 233992765440 2 661 [(6036272835564439,0),(3,0),(5,0),(23,0),(3,0),(11,0),(9836754610298719,0),(3,0),(6225161171038519,0),(7,0),(3,0),(5663950254108439,0)] (by decide)
private lemma b_3_2_1_1_12 : barrier 234679354715 233992765440 2 := block (n:=300) (join (join z_3_2_1_1_12_85 (join z_3_2_1_1_12_181 z_3_2_1_1_12_277)) (join (join z_3_2_1_1_12_373 z_3_2_1_1_12_469) (join z_3_2_1_1_12_565 z_3_2_1_1_12_661))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_13_85 : safe 234679354715 233992765440 3 85 48 :=
  scan_sound 234679354715 233992765440 3 85 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_13_181 : safe 234679354715 233992765440 3 181 7 :=
  scan_sound 234679354715 233992765440 3 181 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_3_2_1_1_13 : barrier 234679354715 233992765440 3 := block (n:=55) (join z_3_2_1_1_13_85 z_3_2_1_1_13_181) (by decide)
private lemma b_3_2_1_1_14 : barrier 234679354715 233992765440 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_2_1_1_15 : barrier 234679354715 233992765440 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_2_1_1_16 : barrier 234679354715 233992765440 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_2_1_1_1 : certified 234679354715 233992765440 [] := by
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

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [83] := branch (takeCase row_3_2_1_1_1 (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [83] := branch (takeCase (fun _ => quick 710888189953 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [83] := branch (takeCase (fun _ => quick 1159190819290177 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 83] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [83] := branch (takeCase (fun _ => quick 984795758393 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [83] := branch (takeCase (fun _ => quick 18541420930727 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 83] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [83] := branch (takeCase (fun _ => quick 24392307850543 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [83] := branch (takeCase (fun _ => quick 132779054011633 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 83] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [83] := branch (takeCase (fun _ => quick 436794656627369 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 83] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 83] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 83] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [83] := branch (takeCase (fun _ => quick 111474774853 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [83] := branch (takeCase (fun _ => quick 4727080984603 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 83] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [83] := branch (takeCase (fun _ => quick 995637732611 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [83] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 83] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [83] := branch (takeCase (fun _ => quick 68117880211957 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 83] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 83] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 83] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [83] := branch (takeCase (fun _ => quick 5742145272391 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [83] := branch (takeCase (fun _ => quick 344030366526169 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 83] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [83] := branch (takeCase (fun _ => quick 74570801309009 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 83] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 539957610729745 533051736268800 [83] := branch (takeCase (fun _ => quick 7047833563094743 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 83] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 83] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 83] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [83] := branch (takeCase (fun _ => quick 37310195886973 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 83] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 446051939298485 440312636467200 [83] := branch (takeCase (fun _ => quick 257522096634251 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 83] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 83] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 83] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 368477688985705 363078781685760 [83] := branch (takeCase (fun _ => quick 709680156735535 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 83] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 83] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 83] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 83] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 83] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 83] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 83] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 83] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [83] := branch (takeCase (fun _ => quick 19640716609 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [83] := branch (takeCase (fun _ => quick 977031689887 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [83] := branch (takeCase (fun _ => quick 890738053646431 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 83] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [83] := branch (takeCase (fun _ => quick 116336475239 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [83] := branch (takeCase (fun _ => quick 17998018957433 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 83] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [83] := branch (takeCase (fun _ => quick 4827784489009 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [83] := branch (takeCase (fun _ => quick 381073340669359 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 83] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [83] := branch (takeCase (fun _ => quick 327368211259127 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 83] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 541374615685735 532989487779840 [83] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 83] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 83] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 83] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [83] := branch (takeCase (fun _ => quick 2746359578587 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [83] := branch (takeCase (fun _ => quick 13026309988933 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 83] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [83] := branch (takeCase (fun _ => quick 37720122724061 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [83] := branch (takeCase (fun _ => quick 1459105628319155 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 83] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [83] := branch (takeCase (fun _ => quick 109074558207787 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 83] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 447222508609955 441454271011968 [83] := branch (takeCase (fun _ => quick 4058923961055245 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 83] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 83] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 83] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [83] := branch (takeCase (fun _ => quick 4790966180377 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [83] := branch (takeCase (fun _ => quick 227987364082375 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 83] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [83] := branch (takeCase (fun _ => quick 149268363384143 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 497947178773655 492047787265440 [83] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 83] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 369444681025615 364728745574400 [83] := branch (takeCase (fun _ => quick 4467379802001289 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 83] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 83] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 83] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [83] := branch (takeCase (fun _ => quick 94883744303779 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 411347669421715 405742173762528 [83] := branch (takeCase (fun _ => quick 26489036778119677 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 83] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [83] := branch (takeCase (fun _ => quick 19531198091348309 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 83] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 83] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 83] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [83] := branch (takeCase (fun _ => quick 3444981309934897 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 83] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 83] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 83] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 83] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 83] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 83] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 83] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 83] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [83] := branch (takeCase (fun _ => quick 360319025413 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [83] := branch (takeCase (fun _ => quick 6326836919899 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 83] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [83] := branch (takeCase (fun _ => quick 5890651917635 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [83] := branch (takeCase (fun _ => quick 210614485348445 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 83] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [83] := branch (takeCase (fun _ => quick 176969763478453 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 412427164690645 406448125171200 [83] := branch (takeCase (fun _ => quick 4403318180315563 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 83] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [83] := branch (takeCase (fun _ => quick 624111303652883 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 83] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 83] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 83] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [83] := branch (takeCase (fun _ => quick 25099278019975 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [83] := branch (takeCase (fun _ => quick 388537367573401 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 459205293010945 452897618374656 [83] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 83] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [83] := branch (takeCase (fun _ => quick 743727921798161 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 340700701266185 336618611779464 [83] := branch (takeCase (fun _ => quick 15256434483773807 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 83] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [83] := branch (takeCase (fun _ => quick 3861292038848023 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 83] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 83] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 83] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [83] := branch (takeCase (fun _ => quick 55464118678333 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [83] := branch (takeCase (fun _ => quick 4182203673407779 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 83] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [83] := branch (takeCase (fun _ => quick 1792079149017035 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 83] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 83] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 83] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [83] := branch (takeCase (fun _ => quick 1037445236115823 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 83] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 83] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 83] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 83] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 83] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 83] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 83] := branch (takeCase row_5_6_1 (capEnd (by decide)))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [31, 83] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 83] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 83] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [83] := branch (takeCase (fun _ => quick 2353546268377 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [83] := branch (takeCase (fun _ => quick 98746707287047 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 314193095218015 309064050647040 [83] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 83] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [83] := branch (takeCase (fun _ => quick 58925908053647 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [83] := branch (takeCase (fun _ => quick 1916136989809361 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 83] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [83] := branch (takeCase (fun _ => quick 2231365538101321 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 83] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 83] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 83] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [83] := branch (takeCase (fun _ => quick 300104367065827 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [83] := branch (takeCase (fun _ => quick 4306977165978301 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 83] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [83] := branch (takeCase (fun _ => quick 8914802965969685 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 83] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 83] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 83] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [83] := branch (takeCase (fun _ => quick 964312842486769 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 83] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 83] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 83] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 83] := branch (capEnd (by decide))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [31, 83] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 83] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [31, 83] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 83] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 83] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 83] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 83] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [83] := branch (takeCase (fun _ => quick 45820705590013 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [83] := branch (takeCase (fun _ => quick 1006222561825123 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 83] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [83] := branch (takeCase (fun _ => quick 436969900131851 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 83] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 83] := branch (capEnd (by decide))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [31, 83] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 83] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [83] := branch (takeCase (fun _ => quick 350286730726063 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 83] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [31, 83] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 83] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 83] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 83] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 83] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 83] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 83] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 83] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 83] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [83] := branch (takeCase (fun _ => quick 113485865142961 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 83] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 83] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 83] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 83] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 83] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 83] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 83] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 83] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 83] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 83] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 83] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 83] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 83] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 83] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 83] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 83] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 83] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 83] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 83] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 83] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 83] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 83] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 83] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 83] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 83] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 83] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 83] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 31, 83] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 83] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 83] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 83] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 83, 93, 95, 115, 155, 195, 247, 249, 285, 299, 345, 403, 415, 437, 465, 589, 713, 741, 897, 1079, 1209, 1235, 1245, 1311, 1495, 1577, 1767, 1909, 2015, 2139, 2185, 2573, 2945, 3237, 3565, 3705, 4485, 4731, 5395, 5681, 5727, 6045, 6555, 7657, 7719, 7885, 8835, 9269, 9545, 10695, 12865, 13547, 16185, 17043, 20501, 22971, 23655, 24817, 27807, 28405, 28635, 33449, 36271, 38285, 38595, 40641, 46345, 48887, 59179, 61503, 67735, 74451, 85215, 100347, 102505, 108813, 114855, 124085, 139035, 146661, 167245, 176111, 177537, 181355, 203205, 244435, 295895, 307515, 372255, 471523, 501735, 528333, 544065, 635531, 733305, 769327, 880555, 887685, 1124401, 1414569, 1906593, 2307981, 2357615, 2641665, 3177655, 3373203, 3846635, 5622005, 7072845, 9532965, 11539905, 14617213, 16866015, 43851639, 73086065]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 219258195 31 31 214262445 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 85 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*83^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*83^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 83 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 219258195 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 83))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 85^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 85^8 ≤ m := by
      rw [show 85^8=85^7*85 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 219258195*85^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 85 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 85) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=83) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*83^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (83^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 83)]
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
  have lim : 3*N*85^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 219258195 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*83^(h-1)*m
  have en : 3*N*m = 219258195*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 83) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (43851639*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 219258195*M = 43851639*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (43851639*M) := (show Odd 43851639 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 83 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (83, 1, false)] 85 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*83^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := caseK
