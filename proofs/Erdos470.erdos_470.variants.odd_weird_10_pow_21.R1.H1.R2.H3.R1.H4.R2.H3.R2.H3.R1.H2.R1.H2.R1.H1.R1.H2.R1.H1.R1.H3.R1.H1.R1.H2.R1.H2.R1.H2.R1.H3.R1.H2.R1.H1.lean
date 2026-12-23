import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private lemma z_1_1_1_1_11_55 : safe 70756855 69672960 1 55 38 :=
  scan_sound 70756855 69672960 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(73057505,74),(3,0),(938774149,67),(43001291,62),(3,0),(7,0),(832419629,54),(3,0),(855428401,49),(5,0),(3,0),(768637339,42),(7,0),(3,0),(5,0),(1236770243,36),(3,0),(1080451495,33),(65,0),(3,0),(88461673,29),(1321775759,29),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(293095325,20),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 70756855 69672960 1 := block (n:=38) z_1_1_1_1_11_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_55 : safe 70756855 69672960 2 55 38 :=
  scan_sound 70756855 69672960 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(15796262411,0),(3,0),(1353886931,0),(295124339,0),(3,0),(7,0),(64357307843,0),(3,0),(95,0),(5,0),(3,0),(68913941267,0),(7,0),(3,0),(5,0),(115889225891,0),(3,0),(45891652379,0),(102699813779,0),(3,0),(65,0),(138659527019,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(219075160547,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 70756855 69672960 2 := block (n:=38) z_1_1_1_1_12_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_55 : safe 70756855 69672960 3 55 38 :=
  scan_sound 70756855 69672960 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(1920695827097,0),(3,0),(4260017553685,0),(65,0),(3,0),(7,0),(2613576049229,0),(3,0),(3445,0),(5,0),(3,0),(4507352414539,0),(7,0),(3,0),(5,0),(8917440089987,0),(3,0),(14203188209023,0),(65,0),(3,0),(5704883655217,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(27102498104477,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 70756855 69672960 3 := block (n:=38) z_1_1_1_1_13_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_55 : safe 70756855 69672960 4 55 38 :=
  scan_sound 70756855 69672960 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(39081350121971,0),(3,0),(257945933716931,0),(275191073771267,0),(3,0),(7,0),(165112139346083,0),(3,0),(375592768623539,0),(5,0),(3,0),(748123829817923,0),(7,0),(3,0),(5,0),(16662242249315,0),(3,0),(463892516357651,0),(146857194447683,0),(3,0),(818851037171411,0),(1602980958107315,0),(3,0),(1996737152915363,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1568238981737699,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 70756855 69672960 4 := block (n:=38) z_1_1_1_1_14_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_55 : safe 70756855 69672960 5 55 38 :=
  scan_sound 70756855 69672960 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(2691310542761105,0),(3,0),(18353928603799717,0),(983045453188331,0),(3,0),(7,0),(23922930541584749,0),(3,0),(95,0),(5,0),(3,0),(14179896768451579,0),(7,0),(3,0),(5,0),(78628564813443395,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(208059603481460639,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 70756855 69672960 5 := block (n:=38) z_1_1_1_1_15_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_55 : safe 70756855 69672960 6 55 5 :=
  scan_sound 70756855 69672960 6 55 [(5,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 70756855 69672960 6 := block (n:=5) z_1_1_1_1_16_55 (by decide)
private lemma row_1_1_1_1_1 : certified 70756855 69672960 [] := by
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
private lemma z_1_1_1_1_21_55 : safe 3750113315 3693957120 1 55 40 :=
  scan_sound 3750113315 3693957120 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(20626366333,0),(3,0),(22044884753,0),(54453759487,1),(3,0),(7,0),(40536058393,0),(3,0),(43317899405,0),(5,0),(3,0),(46274718863,0),(7,0),(3,0),(5,0),(29068604695,0),(3,0),(49993338347,0),(65,0),(3,0),(61606763237,0),(59134339123,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(62631929545,0),(3,0),(56275476413,0),(7,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 3750113315 3693957120 1 := block (n:=40) z_1_1_1_1_21_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_55 : safe 3750113315 3693957120 2 55 40 :=
  scan_sound 3750113315 3693957120 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(1183278327103,0),(3,0),(3294914427367,0),(3166993456135,0),(3,0),(7,0),(1256870014231,0),(3,0),(95,0),(5,0),(3,0),(83638126375,0),(7,0),(3,0),(5,0),(1185214490743,0),(3,0),(2074677508111,0),(1536895673767,0),(3,0),(65,0),(7697441019679,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11788922537143,0),(3,0),(11613006969535,0),(7,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 3750113315 3693957120 2 := block (n:=40) z_1_1_1_1_22_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_55 : safe 3750113315 3693957120 3 55 40 :=
  scan_sound 3750113315 3693957120 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(175950252827989,0),(3,0),(136572200884577,0),(65,0),(3,0),(7,0),(25714105453753,0),(3,0),(3445,0),(5,0),(3,0),(312901379474303,0),(7,0),(3,0),(5,0),(450315949946839,0),(3,0),(262708870147427,0),(65,0),(3,0),(435543605051789,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(825319327330249,0),(3,0),(810733319512085,0),(7,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 3750113315 3693957120 3 := block (n:=40) z_1_1_1_1_23_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_55 : safe 3750113315 3693957120 4 55 40 :=
  scan_sound 3750113315 3693957120 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7176243236763271,0),(3,0),(13811569556559127,0),(13348851624646999,0),(3,0),(7,0),(25554921340074103,0),(3,0),(13968815325946183,0),(5,0),(3,0),(13267259328575383,0),(7,0),(3,0),(5,0),(16808926624383799,0),(3,0),(31863257077769767,0),(72781703500194967,0),(3,0),(13805732807287783,0),(102876065957832775,0),(3,0),(31860537301017463,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(176131030172650423,0),(3,0),(192250950471899527,0),(7,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 3750113315 3693957120 4 := block (n:=40) z_1_1_1_1_24_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_55 : safe 3750113315 3693957120 5 55 6 :=
  scan_sound 3750113315 3693957120 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 3750113315 3693957120 5 := block (n:=6) z_1_1_1_1_25_55 (by decide)
private lemma b_1_1_1_1_26 : barrier 3750113315 3693957120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 3750113315 3693957120 [] := by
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

private lemma row_1_1_1_1 : certified 1335035 1290240 [53] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 35043089339 (by decide)) (takeCase (fun _ => quick 492243487279 (by decide)) (takeCase (fun _ => quick 45825720120659 (by decide)) (takeCase (fun _ => quick 4731833918963815 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_55 : safe 3325572185 3276080640 1 55 40 :=
  scan_sound 3325572185 3276080640 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(37114017775,0),(3,0),(25351728011,0),(6598326565,0),(3,0),(7,0),(42888817507,0),(3,0),(32675102879,0),(5,0),(3,0),(33873521237,0),(7,0),(3,0),(5,0),(24270984877,0),(3,0),(6533629961,0),(65,0),(3,0),(12192797159,0),(27117192097,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(52433507827,0),(3,0),(75380582063,0),(7,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 3325572185 3276080640 1 := block (n:=40) z_1_1_1_2_11_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_55 : safe 3325572185 3276080640 2 55 40 :=
  scan_sound 3325572185 3276080640 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(2386506550429,0),(1140615228925,0),(3,0),(7,0),(446496263341,0),(3,0),(95,0),(5,0),(3,0),(701726889565,0),(7,0),(3,0),(5,0),(3251067883981,0),(3,0),(5582759104213,0),(4160026186717,0),(3,0),(65,0),(2852584921477,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9624351170701,0),(3,0),(10608749610853,0),(7,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 3325572185 3276080640 2 := block (n:=40) z_1_1_1_2_12_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_55 : safe 3325572185 3276080640 3 55 40 :=
  scan_sound 3325572185 3276080640 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(154693836078587,0),(65,0),(3,0),(7,0),(80518020794947,0),(3,0),(3445,0),(5,0),(3,0),(235204236430757,0),(7,0),(3,0),(5,0),(379561189848301,0),(3,0),(148327032265649,0),(65,0),(3,0),(238643453303711,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(648014533101811,0),(3,0),(118801138563575,0),(7,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 3325572185 3276080640 3 := block (n:=40) z_1_1_1_2_13_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_55 : safe 3325572185 3276080640 4 55 40 :=
  scan_sound 3325572185 3276080640 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(1423979161280173,0),(1645390463927149,0),(3,0),(7,0),(8193878678941645,0),(3,0),(14972842690389949,0),(5,0),(3,0),(34564878103928365,0),(7,0),(3,0),(5,0),(25423693507445773,0),(3,0),(31929822751133533,0),(60209305350081325,0),(3,0),(80660393010696349,0),(32179116209545405,0),(3,0),(26333641768910029,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10422992020032397,0),(3,0),(163863614663572093,0),(7,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 3325572185 3276080640 4 := block (n:=40) z_1_1_1_2_14_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_55 : safe 3325572185 3276080640 5 55 7 :=
  scan_sound 3325572185 3276080640 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 3325572185 3276080640 5 := block (n:=7) z_1_1_1_2_15_55 (by decide)
private lemma b_1_1_1_2_16 : barrier 3325572185 3276080640 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 3325572185 3276080640 [] := by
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

private lemma row_1_1_1_2 : certified 62746645 60668160 [53] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 17911014137 (by decide)) (takeCase (fun _ => quick 90704198197 (by decide)) (takeCase (fun _ => quick 2194226945 (by decide)) (takeCase (fun _ => quick 912876178927645 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 2949092315 2851430400 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 138607338805 134017255680 [53] := branch (takeCase (fun _ => quick 343984167277 (by decide)) (takeCase (fun _ => quick 52345538728025 (by decide)) (takeCase (fun _ => quick 1466685827398933 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 6514544923835 6298811043840 [53] := branch (takeCase (fun _ => quick 67205338193699 (by decide)) (takeCase (fun _ => quick 2889950308150519 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 306183611420245 296044119087360 [53] := branch (takeCase (fun _ => quick 857455975538509 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [47, 53] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_55 : safe 1627407665 1605381120 1 55 47 :=
  scan_sound 1627407665 1605381120 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(3878059117,0),(3,0),(7,0),(395,0),(3,0),(26659836407,1),(5,0),(3,0),(8173795613,0),(7,0),(3,0),(5,0),(28233910069,0),(3,0),(26944070897,0),(65,0),(3,0),(14630623871,0),(32507397193,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(28476469867,0),(3,0),(303225479,0),(7,0),(3,0),(115,0),(38426857183,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1627407665 1605381120 1 := block (n:=47) z_1_1_2_1_11_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_55 : safe 1627407665 1605381120 2 55 47 :=
  scan_sound 1627407665 1605381120 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(1646707805797,0),(7,0),(3,0),(5,0),(936211713877,0),(3,0),(2375550530461,0),(271386635749,0),(3,0),(65,0),(1204110203341,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2058186299413,0),(3,0),(4282352775853,0),(7,0),(3,0),(5852913724549,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1627407665 1605381120 2 := block (n:=47) z_1_1_2_1_12_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_55 : safe 1627407665 1605381120 3 55 47 :=
  scan_sound 1627407665 1605381120 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(3445,0),(5,0),(3,0),(67167806606573,0),(7,0),(3,0),(5,0),(275270297781109,0),(3,0),(83495677218521,0),(65,0),(3,0),(212520342725879,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(32241539685739,0),(3,0),(444180016141583,0),(7,0),(3,0),(115,0),(737110121557783,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1627407665 1605381120 3 := block (n:=47) z_1_1_2_1_13_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_55 : safe 1627407665 1605381120 4 55 47 :=
  scan_sound 1627407665 1605381120 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(421351786350277,0),(5,0),(3,0),(12829727250707125,0),(7,0),(3,0),(5,0),(12691230286175125,0),(3,0),(1240618926062437,0),(30320977799921077,0),(3,0),(20634413135002789,0),(7769514971105221,0),(3,0),(36568184731616341,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(49850927938425109,0),(3,0),(35993654007055237,0),(7,0),(3,0),(101556966186019573,0),(9951114763821349,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1627407665 1605381120 4 := block (n:=47) z_1_1_2_1_14_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_55 : safe 1627407665 1605381120 5 55 11 :=
  scan_sound 1627407665 1605381120 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1627407665 1605381120 5 := block (n:=11) z_1_1_2_1_15_55 (by decide)
private lemma b_1_1_2_1_16 : barrier 1627407665 1605381120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1627407665 1605381120 [] := by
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

private lemma row_1_1_2_1 : certified 30705805 29729280 [53] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 12764037473 (by decide)) (takeCase (fun _ => quick 421530643453 (by decide)) (takeCase (fun _ => quick 42624775321001 (by decide)) (takeCase (fun _ => quick 1238381271538213 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_55 : safe 76488160255 75486358080 1 55 48 :=
  scan_sound 76488160255 75486358080 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(717016375225,0),(5,0),(3,0),(684962890099,0),(7,0),(3,0),(5,0),(216953722331,0),(3,0),(680711775967,0),(65,0),(3,0),(1016727604657,0),(765657173639,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(152390682245,0),(3,0),(259295996713,0),(7,0),(3,0),(115,0),(1088081881169,0),(3,0),(11,0),(5,0),(3,0),(1846926049999,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_151 : safe 76488160255 75486358080 1 151 1 :=
  scan_sound 76488160255 75486358080 1 151 [(95,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 76488160255 75486358080 1 := block (n:=49) (join z_1_1_2_2_11_55 z_1_1_2_2_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_55 : safe 76488160255 75486358080 2 55 48 :=
  scan_sound 76488160255 75486358080 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(104315085071723,0),(7,0),(3,0),(5,0),(25757559445307,0),(3,0),(25655658894707,0),(72701235111275,0),(3,0),(65,0),(29842834275011,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(98041098658619,0),(3,0),(128834258578019,0),(7,0),(3,0),(19224279552011,0),(65,0),(3,0),(11,0),(5,0),(3,0),(281494945318931,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_151 : safe 76488160255 75486358080 2 151 1 :=
  scan_sound 76488160255 75486358080 2 151 [(212296078766795,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 76488160255 75486358080 2 := block (n:=49) (join z_1_1_2_2_12_55 z_1_1_2_2_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_55 : safe 76488160255 75486358080 3 55 48 :=
  scan_sound 76488160255 75486358080 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(3445,0),(5,0),(3,0),(1978713307804579,0),(7,0),(3,0),(5,0),(7065820097816987,0),(3,0),(8482268627062135,0),(65,0),(3,0),(5868471623267257,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8755110964874117,0),(3,0),(28707321793551649,0),(7,0),(3,0),(115,0),(9383253748127129,0),(3,0),(11,0),(5,0),(3,0),(38304512866147399,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_151 : safe 76488160255 75486358080 3 151 1 :=
  scan_sound 76488160255 75486358080 3 151 [(1235,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 76488160255 75486358080 3 := block (n:=49) (join z_1_1_2_2_13_55 z_1_1_2_2_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_55 : safe 76488160255 75486358080 4 55 15 :=
  scan_sound 76488160255 75486358080 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(471972775737736907,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 76488160255 75486358080 4 := block (n:=15) z_1_1_2_2_14_55 (by decide)
private lemma b_1_1_2_2_15 : barrier 76488160255 75486358080 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 76488160255 75486358080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 76488160255 75486358080 [] := by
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

private lemma row_1_1_2_2 : certified 1443172835 1397895520 [53] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 765657007151 (by decide)) (takeCase (fun _ => quick 27481215399059 (by decide)) (takeCase (fun _ => quick 586548862709863 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 67829123245 65701708800 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 3187968792515 3087980932960 [53] := branch (takeCase (fun _ => quick 2372202824027 (by decide)) (takeCase (fun _ => quick 788843269162447 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 149834533248205 145135104468480 [53] := branch (takeCase (fun _ => quick 272196143349973 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [47, 53] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_3_1 : certified 706233515 683827200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 33192975205 32154124800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1560069834635 1511258112000 [53] := branch (takeCase (fun _ => quick 3445 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 73323282227845 71029145510400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [47, 53] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 16243370845 15728079360 [53] := branch (takeCase (fun _ => quick 7685015749 (by decide)) (takeCase (fun _ => quick 4544729017937 (by decide)) (takeCase (fun _ => quick 414846894522157 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 763438429715 739547398240 [53] := branch (takeCase (fun _ => quick 6596971758539 (by decide)) (takeCase (fun _ => quick 119716262322911 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 35881606196605 34759055385600 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 1686435491240435 1633675930791520 [53] := branch (takeCase (fun _ => quick 8512938358393835 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [47, 53] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 373597529435 361745879040 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 17559083883445 17009592687360 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 825276942521915 799458392678400 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [47, 53] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 8592743177005 8320155271680 [53] := branch (takeCase (fun _ => quick 73004866064245 (by decide)) (takeCase (fun _ => quick 963156002896961 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 403858929319235 391220634337120 [53] := branch (takeCase (fun _ => quick 2968967651968859 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [47, 53] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 197633093071115 191363571302400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [47, 53] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [47, 53] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 47, 53] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_55 : safe 1344380245 1327269888 1 55 48 :=
  scan_sound 1344380245 1327269888 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(11707798463,0),(3,0),(33851076139,0),(5,0),(3,0),(14657474905,0),(7,0),(3,0),(5,0),(31455695249,0),(3,0),(131660653213,0),(13,0),(3,0),(114676813843,0),(28991179541,1),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(18772824955,0),(7,0),(3,0),(23,0),(3636681971,0),(3,0),(11,0),(5,0),(3,0),(24949610221,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_151 : safe 1344380245 1327269888 1 151 3 :=
  scan_sound 1344380245 1327269888 1 151 [(19,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1344380245 1327269888 1 := block (n:=51) (join z_1_2_1_1_11_55 z_1_2_1_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_55 : safe 1344380245 1327269888 2 55 48 :=
  scan_sound 1344380245 1327269888 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(562003384721,0),(3,0),(19,0),(5,0),(3,0),(4370417037569,0),(7,0),(3,0),(5,0),(452334939953,0),(3,0),(8846966016473,0),(3900468231809,0),(3,0),(13,0),(10723023686729,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(21370698143657,0),(7,0),(3,0),(7199503770785,0),(13,0),(3,0),(11,0),(5,0),(3,0),(6463517501177,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_151 : safe 1344380245 1327269888 2 151 3 :=
  scan_sound 1344380245 1327269888 2 151 [(1002758125793,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1344380245 1327269888 2 := block (n:=51) (join z_1_2_1_1_12_55 z_1_2_1_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_55 : safe 1344380245 1327269888 3 55 48 :=
  scan_sound 1344380245 1327269888 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(65784358297631,0),(3,0),(3445,0),(5,0),(3,0),(178676591925481,0),(7,0),(3,0),(5,0),(16058663018705,0),(3,0),(863902459816549,0),(65,0),(3,0),(291784961905963,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(2451383979069283,0),(7,0),(3,0),(115,0),(620248290690251,0),(3,0),(11,0),(5,0),(3,0),(308354358216661,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_151 : safe 1344380245 1327269888 3 151 3 :=
  scan_sound 1344380245 1327269888 3 151 [(247,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1344380245 1327269888 3 := block (n:=51) (join z_1_2_1_1_13_55 z_1_2_1_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_55 : safe 1344380245 1327269888 4 55 48 :=
  scan_sound 1344380245 1327269888 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5223719778891569,0),(3,0),(63751516377936353,0),(5,0),(3,0),(3215595647214353,0),(7,0),(3,0),(5,0),(24618651813686897,0),(3,0),(8195004873875969,0),(23742789700812305,0),(3,0),(126899482038953537,0),(73797761521570529,0),(3,0),(73910608814605361,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(1282346463803297,0),(7,0),(3,0),(110076282608634449,0),(26201906475295937,0),(3,0),(11,0),(5,0),(3,0),(623592346475389505,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_151 : safe 1344380245 1327269888 4 151 3 :=
  scan_sound 1344380245 1327269888 4 151 [(122377896251607761,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1344380245 1327269888 4 := block (n:=51) (join z_1_2_1_1_14_55 z_1_2_1_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_55 : safe 1344380245 1327269888 5 55 13 :=
  scan_sound 1344380245 1327269888 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(821119629818841215,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1344380245 1327269888 5 := block (n:=13) z_1_2_1_1_15_55 (by decide)
private lemma b_1_2_1_1_16 : barrier 1344380245 1327269888 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1344380245 1327269888 [] := by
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

private lemma row_1_2_1_1 : certified 25365665 24579072 [53] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 64909724749 (by decide)) (takeCase (fun _ => quick 535090039481 (by decide)) (takeCase (fun _ => quick 93877671714037 (by decide)) (takeCase (fun _ => quick 7429617147657665 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 1192186255 1155728448 [53] := branch (takeCase (fun _ => quick 52784329951 (by decide)) (takeCase (fun _ => quick 2382821424899 (by decide)) (takeCase (fun _ => quick 1012565280151 (by decide)) (takeCase (fun _ => quick 620155274525531 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 56032753985 54319749120 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 2633539437295 2553028720704 [53] := branch (takeCase (fun _ => quick 121655692454911 (by decide)) (takeCase (fun _ => quick 3227782242090467 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 123776353552865 119992350385152 [53] := branch (takeCase (fun _ => quick 1450009351825073 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [47, 53] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_2_1 : certified 583410295 566342784 [53] := branch (takeCase (fun _ => quick 9809163319 (by decide)) (takeCase (fun _ => quick 1434186379067 (by decide)) (takeCase (fun _ => quick 7489278128047 (by decide)) (takeCase (fun _ => quick 1203353253511763 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 27420283865 26629909656 [53] := branch (takeCase (fun _ => quick 36891450713 (by decide)) (takeCase (fun _ => quick 74870435837389 (by decide)) (takeCase (fun _ => quick 374548431577025 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 1288753341655 1251617552640 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 60571407057785 58826036772888 [53] := branch (takeCase (fun _ => quick 1920393922207001 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [47, 53] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_3_1 : certified 13418436785 13026908160 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_2 : certified 630666528895 612536077440 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 29641326858065 28789467033600 [53] := branch (takeCase (fun _ => quick 3445 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 1393142362329055 1353105221973120 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [47, 53] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 308624046055 299619911808 [53] := branch (takeCase (fun _ => quick 2154985788103 (by decide)) (takeCase (fun _ => quick 316156626684299 (by decide)) (takeCase (fun _ => quick 1353293777507263 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 14505330164585 14088377936472 [53] := branch (takeCase (fun _ => quick 232288734901625 (by decide)) (takeCase (fun _ => quick 23230004199173701 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 681750517735495 662160005095680 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [47, 53] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 7098353059265 6891258995712 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 333622593785455 324032740694208 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [47, 53] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 163262120363095 158498957925504 [53] := branch (takeCase (fun _ => quick 2116680107178583 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [47, 53] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [47, 53] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 47, 53] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_55 : safe 25543224655 25221611520 1 55 48 :=
  scan_sound 25543224655 25221611520 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(136078035749,0),(3,0),(218494610569,0),(5,0),(3,0),(438750707299,0),(7,0),(3,0),(5,0),(470897448011,0),(3,0),(109134239887,0),(65,0),(3,0),(150252048385,0),(529012497719,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(220009568789,0),(3,0),(638401018873,0),(7,0),(3,0),(115,0),(91855350689,0),(3,0),(11,0),(5,0),(3,0),(346370305279,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_151 : safe 25543224655 25221611520 1 151 4 :=
  scan_sound 25543224655 25221611520 1 151 [(95,0),(3,0),(5,0),(161069437607,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 25543224655 25221611520 1 := block (n:=52) (join z_1_3_1_1_11_55 z_1_3_1_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_55 : safe 25543224655 25221611520 2 55 48 :=
  scan_sound 25543224655 25221611520 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(27968612236571,0),(7,0),(3,0),(5,0),(6807981294635,0),(3,0),(16020100142051,0),(44186304014747,0),(3,0),(65,0),(11420802594227,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(40261024734059,0),(3,0),(30957605073107,0),(7,0),(3,0),(78741334224635,0),(65,0),(3,0),(11,0),(5,0),(3,0),(82051273813571,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_151 : safe 25543224655 25221611520 2 151 4 :=
  scan_sound 25543224655 25221611520 2 151 [(82803138466235,0),(3,0),(5,0),(32936177349395,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 25543224655 25221611520 2 := block (n:=52) (join z_1_3_1_1_12_55 z_1_3_1_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_55 : safe 25543224655 25221611520 3 55 48 :=
  scan_sound 25543224655 25221611520 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(3445,0),(5,0),(3,0),(2459317656935059,0),(7,0),(3,0),(5,0),(4543087270772747,0),(3,0),(3198922258999975,0),(65,0),(3,0),(2812667071228297,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4818039822446357,0),(3,0),(664001207729521,0),(7,0),(3,0),(115,0),(4726066795868009,0),(3,0),(11,0),(5,0),(3,0),(16655722251388279,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_151 : safe 25543224655 25221611520 3 151 4 :=
  scan_sound 25543224655 25221611520 3 151 [(1235,0),(3,0),(5,0),(15653478332808047,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 25543224655 25221611520 3 := block (n:=52) (join z_1_3_1_1_13_55 z_1_3_1_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_55 : safe 25543224655 25221611520 4 55 26 :=
  scan_sound 25543224655 25221611520 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(29179207827057851,0),(5,0),(3,0),(270194540156777675,0),(7,0),(3,0),(5,0),(52942202869532651,0),(3,0),(275456441126150171,0),(531110358131072459,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 25543224655 25221611520 4 := block (n:=26) z_1_3_1_1_14_55 (by decide)
private lemma b_1_3_1_1_15 : barrier 25543224655 25221611520 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 25543224655 25221611520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 25543224655 25221611520 [] := by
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

private lemma row_1_3_1_1 : certified 481947635 467066880 [53] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 266960699935 (by decide)) (takeCase (fun _ => quick 11183043718019 (by decide)) (takeCase (fun _ => quick 473981300474839 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 22651538845 21961873920 [53] := branch (takeCase (fun _ => quick 54212588677 (by decide)) (takeCase (fun _ => quick 4066870179089 (by decide)) (takeCase (fun _ => quick 92246823117037 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 1064622325715 1032217804800 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 50037249308605 48514246556160 [53] := branch (takeCase (fun _ => quick 245507349164389 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [47, 53] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_2_1 : certified 11084795605 10761999360 [53] := branch (takeCase (fun _ => quick 69289953997 (by decide)) (takeCase (fun _ => quick 4715591024441 (by decide)) (takeCase (fun _ => quick 137686577149813 (by decide)) (takeCase (fun _ => quick 13966385313744449 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 520985393435 506038178240 [53] := branch (takeCase (fun _ => quick 4186666969283 (by decide)) (takeCase (fun _ => quick 152789858441047 (by decide)) (takeCase (fun _ => quick 8538095109429659 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 24486313491445 23784018585600 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 1150856734097915 1117849097731520 [53] := branch (takeCase (fun _ => quick 5540665545454307 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [47, 53] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 254950298915 247545446400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 11982664049005 11639793177600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 563185210303235 547075436544000 [53] := branch (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [47, 53] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5863856875045 5693564728320 [53] := branch (takeCase (fun _ => quick 8266856644861 (by decide)) (takeCase (fun _ => quick 461957790768809 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 275601273127115 267716158162880 [53] := branch (takeCase (fun _ => quick 1352694305746835 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [47, 53] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 134868708126035 130952008212480 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [47, 53] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [47, 53] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 47, 53] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 9157005065 8874335232 [53] := branch (takeCase (fun _ => quick 233551454537 (by decide)) (takeCase (fun _ => quick 8083567938373 (by decide)) (takeCase (fun _ => quick 75665243280593 (by decide)) (takeCase (fun _ => quick 7732696593728941 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 430379238055 417278637888 [53] := branch (takeCase (fun _ => quick 8227229587975 (by decide)) (takeCase (fun _ => quick 547057934563019 (by decide)) (takeCase (fun _ => quick 10808485229086975 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 20227824188585 19612280862720 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 950707736863495 921777385429824 [53] := branch (takeCase (fun _ => quick 48006139235726887 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [47, 53] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 210611116495 204479474304 [53] := branch (takeCase (fun _ => quick 6700920875167 (by decide)) (takeCase (fun _ => quick 552406202048003 (by decide)) (takeCase (fun _ => quick 5815101196798807 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 9898722475265 9614795281336 [53] := branch (takeCase (fun _ => quick 492084295286321 (by decide)) (takeCase (fun _ => quick 5161726412750781 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 465239956337455 451899638211840 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [47, 53] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4844055679385 4703397672960 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 227670616931095 221157678080640 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [47, 53] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 111413280625855 108178516242048 [53] := branch (takeCase (fun _ => quick 3741123514538671 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [47, 53] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [47, 53] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 47, 53] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 173983096235 168612433920 [53] := branch (takeCase (fun _ => quick 298043176115 (by decide)) (takeCase (fun _ => quick 34090786041415 (by decide)) (takeCase (fun _ => quick 5013896825207819 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 8177205523045 7928297153280 [53] := branch (takeCase (fun _ => quick 18253614817981 (by decide)) (takeCase (fun _ => quick 2042045474359913 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 384328659583115 372633478963200 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [47, 53] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 4001611213405 3885111498240 [53] := branch (takeCase (fun _ => quick 37947457092037 (by decide)) (takeCase (fun _ => quick 2204233945173329 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 188075727030035 182681180240160 [53] := branch (takeCase (fun _ => quick 62686059508235 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [47, 53] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 92037057908315 89364589977600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [47, 53] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [47, 53] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 47, 53] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3305678828465 3203636308992 [53] := branch (takeCase (fun _ => quick 64924943209697 (by decide)) (takeCase (fun _ => quick 5647361986670461 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 155366904937855 150637648945728 [53] := branch (takeCase (fun _ => quick 4645290780315631 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [47, 53] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 76030613054695 73817119953024 [53] := branch (takeCase (fun _ => quick 1553835484909255 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [47, 53] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3_1 : certified 1748704100257985 1697927243765760 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [47, 53] := branch (takeCase row_1_6_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [47, 53] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 47, 53] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 62807897740835 60869089935360 [53] := branch (takeCase (fun _ => quick 591416700061115 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [47, 53] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2_1 : certified 1444581648039205 1402525280593920 [53] := branch (takeCase (fun _ => quick 7437981034392061 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [47, 53] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [47, 53] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 47, 53] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1193350057075865 1156512708836352 [53] := branch (takeCase (fun _ => quick 52455454679519417 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [47, 53] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [47, 53] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 47, 53] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [47, 53] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 47, 53] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [47, 53] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 47, 53] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 47, 53] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_55 : safe 919839115 910725120 1 55 48 :=
  scan_sound 919839115 910725120 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(15483438979,1),(65,0),(3,0),(10938262477,0),(3638917643,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4844220881,0),(3,0),(15324676453,0),(7,0),(3,0),(115,0),(4688093933,0),(3,0),(11,0),(5,0),(3,0),(8529786163,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_151 : safe 919839115 910725120 1 151 26 :=
  scan_sound 919839115 910725120 1 151 [(95,0),(3,0),(5,0),(1034417339,0),(3,0),(7,0),(10648909445,0),(3,0),(20148966073,0),(13,0),(3,0),(12153828427,0),(5,0),(3,0),(18334185493,0),(65,0),(3,0),(5,0),(11,0),(3,0),(27939345937,0),(5520614255,0),(3,0),(27826227427,0),(7118865113,0),(3,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 919839115 910725120 1 := block (n:=74) (join z_2_1_1_1_11_55 z_2_1_1_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_55 : safe 919839115 910725120 2 55 48 :=
  scan_sound 919839115 910725120 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(316697908679,0),(861756121631,0),(3,0),(65,0),(1275773790551,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1033768523183,0),(3,0),(1684047729143,0),(7,0),(3,0),(1139798827007,0),(65,0),(3,0),(11,0),(5,0),(3,0),(634468365479,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_151 : safe 919839115 910725120 2 151 26 :=
  scan_sound 919839115 910725120 2 151 [(371608966079,0),(3,0),(5,0),(25412919095,0),(3,0),(7,0),(95,0),(3,0),(2331877989791,0),(13,0),(3,0),(3024071421911,0),(5,0),(3,0),(608536000535,0),(4916190291431,0),(3,0),(5,0),(11,0),(3,0),(845,0),(630671302703,0),(3,0),(95,0),(3330514517855,0),(3,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 919839115 910725120 2 := block (n:=74) (join z_2_1_1_1_12_55 z_2_1_1_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_55 : safe 919839115 910725120 3 55 48 :=
  scan_sound 919839115 910725120 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(166492630699195,0),(65,0),(3,0),(134125107817909,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(307014302139089,0),(3,0),(39807186884221,0),(7,0),(3,0),(115,0),(329609284977173,0),(3,0),(11,0),(5,0),(3,0),(445546655020363,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_151 : safe 919839115 910725120 3 151 26 :=
  scan_sound 919839115 910725120 3 151 [(1235,0),(3,0),(5,0),(26976196089059,0),(3,0),(7,0),(99263440350941,0),(3,0),(210133003362889,0),(13,0),(3,0),(487746629766931,0),(5,0),(3,0),(6916656026893,0),(65,0),(3,0),(5,0),(11,0),(3,0),(65850087989137,0),(1287987151998191,0),(3,0),(836458864042459,0),(326819569951913,0),(3,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 919839115 910725120 3 := block (n:=74) (join z_2_1_1_1_13_55 z_2_1_1_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_55 : safe 919839115 910725120 4 55 48 :=
  scan_sound 919839115 910725120 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(11253091924940447,0),(3387592958708879,0),(3,0),(2950214358016607,0),(17477393737232831,0),(3,0),(24235173735291503,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5179712866923695,0),(3,0),(24975094350728447,0),(7,0),(3,0),(33481424361017423,0),(55568144251710431,0),(3,0),(11,0),(5,0),(3,0),(82627067111351903,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_151 : safe 919839115 910725120 4 151 26 :=
  scan_sound 919839115 910725120 4 151 [(85289183668801487,0),(3,0),(5,0),(39439296794841983,0),(3,0),(7,0),(70063971472063103,0),(3,0),(66056470763238287,0),(13,0),(3,0),(56469517270931135,0),(5,0),(3,0),(138672619537904447,0),(10285003739475167,0),(3,0),(5,0),(11,0),(3,0),(14231209080378287,0),(11559607330388399,0),(3,0),(152134767868768799,0),(149564434355576591,0),(3,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 919839115 910725120 4 := block (n:=74) (join z_2_1_1_1_14_55 z_2_1_1_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_55 : safe 919839115 910725120 5 55 15 :=
  scan_sound 919839115 910725120 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 919839115 910725120 5 := block (n:=15) z_2_1_1_1_15_55 (by decide)
private lemma b_2_1_1_1_16 : barrier 919839115 910725120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 919839115 910725120 [] := by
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

private lemma row_2_1_1_1 : certified 17355455 16865280 [53] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 2541457363 (by decide)) (takeCase (fun _ => quick 456434266343 (by decide)) (takeCase (fun _ => quick 18179452575787 (by decide)) (takeCase (fun _ => quick 44015802122975 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_55 : safe 43232438405 42823054080 1 55 48 :=
  scan_sound 43232438405 42823054080 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(200786026691,0),(903800133349,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(736723381759,0),(3,0),(575102119595,0),(7,0),(3,0),(115,0),(154808369059,0),(3,0),(11,0),(5,0),(3,0),(688759917629,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_151 : safe 43232438405 42823054080 1 151 30 :=
  scan_sound 43232438405 42823054080 1 151 [(95,0),(3,0),(5,0),(476698281781,0),(3,0),(7,0),(337144809355,0),(3,0),(1264714752407,0),(13,0),(3,0),(690935083685,0),(5,0),(3,0),(988158678779,0),(65,0),(3,0),(5,0),(11,0),(3,0),(573087890879,0),(625814521537,0),(3,0),(1297754790797,0),(1047226991479,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 43232438405 42823054080 1 := block (n:=78) (join z_2_1_1_2_11_55 z_2_1_1_2_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_55 : safe 43232438405 42823054080 2 55 48 :=
  scan_sound 43232438405 42823054080 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(43215417546073,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(35446632593281,0),(3,0),(61640494442425,0),(7,0),(3,0),(84211507544881,0),(65,0),(3,0),(11,0),(5,0),(3,0),(105216670339849,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_151 : safe 43232438405 42823054080 2 151 30 :=
  scan_sound 43232438405 42823054080 2 151 [(95076055487857,0),(3,0),(5,0),(143405934008185,0),(3,0),(7,0),(95,0),(3,0),(169378342103953,0),(13,0),(3,0),(120240733352665,0),(5,0),(3,0),(207271303148185,0),(252398162216905,0),(3,0),(5,0),(11,0),(3,0),(845,0),(101827545543937,0),(3,0),(95,0),(271713839295697,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 43232438405 42823054080 2 := block (n:=78) (join z_2_1_1_2_12_55 z_2_1_1_2_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_55 : safe 43232438405 42823054080 3 55 48 :=
  scan_sound 43232438405 42823054080 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(5783528297126747,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10084244666248447,0),(3,0),(17290819239466259,0),(7,0),(3,0),(115,0),(20314766480749819,0),(3,0),(11,0),(5,0),(3,0),(27468237425963429,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_151 : safe 43232438405 42823054080 3 151 30 :=
  scan_sound 43232438405 42823054080 3 151 [(1235,0),(3,0),(5,0),(2036955103872397,0),(3,0),(7,0),(36672079304927923,0),(3,0),(11083356314095367,0),(13,0),(3,0),(16484360560570973,0),(5,0),(3,0),(14257771114046339,0),(65,0),(3,0),(5,0),(11,0),(3,0),(39092184948730943,0),(10927481605945153,0),(3,0),(58246244139470357,0),(49567745961523879,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 43232438405 42823054080 3 := block (n:=78) (join z_2_1_1_2_13_55 z_2_1_1_2_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_55 : safe 43232438405 42823054080 4 55 20 :=
  scan_sound 43232438405 42823054080 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 43232438405 42823054080 4 := block (n:=20) z_2_1_1_2_14_55 (by decide)
private lemma b_2_1_1_2_15 : barrier 43232438405 42823054080 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 43232438405 42823054080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 43232438405 42823054080 [] := by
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

private lemma row_2_1_1_2 : certified 815706385 793019520 [53] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 411369462173 (by decide)) (takeCase (fun _ => quick 23233884971209 (by decide)) (takeCase (fun _ => quick 159240064241477 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 38338200095 37272268800 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1801895404465 1751796984960 [53] := branch (takeCase (fun _ => quick 360472557793 (by decide)) (takeCase (fun _ => quick 15832469225597 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 84689084009855 82334458644480 [53] := branch (takeCase (fun _ => quick 574056105213935 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [47, 53] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_55 : safe 21156299645 20984624640 1 55 48 :=
  scan_sound 21156299645 20984624640 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(218066626135,0),(3,0),(460404290531,0),(7,0),(3,0),(115,0),(503834821531,0),(3,0),(11,0),(5,0),(3,0),(579027782981,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_151 : safe 21156299645 20984624640 1 151 48 :=
  scan_sound 21156299645 20984624640 1 151 [(95,0),(3,0),(5,0),(162604129021,0),(3,0),(7,0),(201935190979,0),(3,0),(157592036783,0),(13,0),(3,0),(469151937005,0),(5,0),(3,0),(711994263731,0),(65,0),(3,0),(5,0),(11,0),(3,0),(84526304279,0),(276143541865,0),(3,0),(75560642837,0),(270095334031,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(399418348279,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(113909648231,0),(795443542969,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 21156299645 20984624640 1 := block (n:=96) (join z_2_1_2_1_11_55 z_2_1_2_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_55 : safe 21156299645 20984624640 2 55 48 :=
  scan_sound 21156299645 20984624640 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(39478422539305,0),(3,0),(20860981962529,0),(7,0),(3,0),(68994502613593,0),(65,0),(3,0),(11,0),(5,0),(3,0),(28245191103985,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_151 : safe 21156299645 20984624640 2 151 48 :=
  scan_sound 21156299645 20984624640 2 151 [(5726852837017,0),(3,0),(5,0),(66517590970849,0),(3,0),(7,0),(95,0),(3,0),(13229299199929,0),(13,0),(3,0),(26156395392577,0),(5,0),(3,0),(58194435534337,0),(110688568112305,0),(3,0),(5,0),(11,0),(3,0),(845,0),(69377013024169,0),(3,0),(95,0),(17126097463801,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(207233183900905,0),(3,0),(198014634465505,0),(164201555680465,0),(3,0),(197159003395993,0),(5,0),(3,0),(95,0),(218913755474761,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 21156299645 20984624640 2 := block (n:=96) (join z_2_1_2_1_12_55 z_2_1_2_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_55 : safe 21156299645 20984624640 3 55 48 :=
  scan_sound 21156299645 20984624640 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1852791448550743,0),(3,0),(6456525009991307,0),(7,0),(3,0),(115,0),(4280080623283891,0),(3,0),(11,0),(5,0),(3,0),(8675475010156781,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_151 : safe 21156299645 20984624640 3 151 48 :=
  scan_sound 21156299645 20984624640 3 151 [(1235,0),(3,0),(5,0),(16079626165472533,0),(3,0),(7,0),(475930660687147,0),(3,0),(11787283964693663,0),(13,0),(3,0),(1287696146367077,0),(5,0),(3,0),(2457252299929211,0),(65,0),(3,0),(5,0),(11,0),(3,0),(21592804934319767,0),(6654046363664617,0),(3,0),(15463182794506973,0),(13528706553895231,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(23606537356023607,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(45685070577117145,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 21156299645 20984624640 3 := block (n:=96) (join z_2_1_2_1_13_55 z_2_1_2_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_55 : safe 21156299645 20984624640 4 55 28 :=
  scan_sound 21156299645 20984624640 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 21156299645 20984624640 4 := block (n:=28) z_2_1_2_1_14_55 (by decide)
private lemma b_2_1_2_1_15 : barrier 21156299645 20984624640 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 21156299645 20984624640 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 21156299645 20984624640 [] := by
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

private lemma row_2_1_2_1 : certified 399175465 388604160 [53] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 155498181029 (by decide)) (takeCase (fun _ => quick 3874314152881 (by decide)) (takeCase (fun _ => quick 602053371291149 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 18761246855 18272491440 [53] := branch (takeCase (fun _ => quick 163912681607 (by decide)) (takeCase (fun _ => quick 10345805516731 (by decide)) (takeCase (fun _ => quick 461544652931423 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 881778602185 858815193600 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 41443594302695 40364322195120 [53] := branch (takeCase (fun _ => quick 250492175534663 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 1947848932226665 1897123151266560 [53] := branch (takeCase (fun _ => quick 12465874650230761 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [47, 53] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 9181035695 8938598400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 431508677665 420300345600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 20280907850255 19754302464000 [53] := branch (takeCase (fun _ => quick 3445 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 953202668961985 928452402028800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [47, 53] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 211163820985 205588465920 [53] := branch (takeCase (fun _ => quick 1870020297625 (by decide)) (takeCase (fun _ => quick 51613938376277 (by decide)) (takeCase (fun _ => quick 719036173937569 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 9924699586295 9666940991280 [53] := branch (takeCase (fun _ => quick 58611504184247 (by decide)) (takeCase (fun _ => quick 1423860717218203 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 466460880555865 454350509683200 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [47, 53] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4856767882655 4728535418880 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 228268090484785 222339675841920 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [47, 53] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 111705661301065 108756315336960 [53] := branch (takeCase (fun _ => quick 1007380739693833 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [47, 53] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [47, 53] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 47, 53] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_55 : safe 17476943185 17349313536 1 55 48 :=
  scan_sound 17476943185 17349313536 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(23,0),(417042489599,0),(3,0),(11,0),(5,0),(3,0),(101683223137,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_151 : safe 17476943185 17349313536 1 151 48 :=
  scan_sound 17476943185 17349313536 1 151 [(19,0),(3,0),(5,0),(306019737017,0),(3,0),(7,0),(1305485767175,0),(3,0),(716545299331,0),(13,0),(3,0),(271700230633,0),(5,0),(3,0),(520797269047,0),(13,0),(3,0),(5,0),(11,0),(3,0),(463006809547,0),(1749429224117,0),(3,0),(519183009265,0),(267936130787,0),(3,0),(7,0),(5,0),(3,0),(11,0),(53,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1238046976811,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(446674375387,0),(3838969678277,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_247 : safe 17476943185 17349313536 1 247 14 :=
  scan_sound 17476943185 17349313536 1 247 [(13,0),(3,0),(3170796451663,0),(11,0),(3,0),(2605858760053,0),(7,0),(3,0),(1211765740963,0),(5,0),(3,0),(516047238409,0),(3278397957179,0),(3,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 17476943185 17349313536 1 := block (n:=110) (join z_2_2_1_1_11_55 (join z_2_2_1_1_11_151 z_2_2_1_1_11_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_55 : safe 17476943185 17349313536 2 55 48 :=
  scan_sound 17476943185 17349313536 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(16961875679717,0),(13,0),(3,0),(11,0),(5,0),(3,0),(378165765472157,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_151 : safe 17476943185 17349313536 2 151 48 :=
  scan_sound 17476943185 17349313536 2 151 [(97497621945125,0),(3,0),(5,0),(119681381622989,0),(3,0),(7,0),(19,0),(3,0),(187998751075781,0),(13,0),(3,0),(59535489207725,0),(5,0),(3,0),(195404447819885,0),(559164754198877,0),(3,0),(5,0),(11,0),(3,0),(169,0),(463527797571317,0),(3,0),(19,0),(131048819520773,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(507141001762613,0),(3,0),(458638099782605,0),(363126570665213,0),(3,0),(909276293751845,0),(5,0),(3,0),(19,0),(349287918121493,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_247 : safe 17476943185 17349313536 2 247 14 :=
  scan_sound 17476943185 17349313536 2 247 [(13,0),(3,0),(193928329274045,0),(11,0),(3,0),(813295327803509,0),(7,0),(3,0),(13,0),(5,0),(3,0),(13,0),(1212888778476053,0),(3,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 17476943185 17349313536 2 := block (n:=110) (join z_2_2_1_1_12_55 (join z_2_2_1_1_12_151 z_2_2_1_1_12_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_55 : safe 17476943185 17349313536 3 55 48 :=
  scan_sound 17476943185 17349313536 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(2493898397911607,0),(3,0),(11,0),(5,0),(3,0),(8388111099628777,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_151 : safe 17476943185 17349313536 3 151 48 :=
  scan_sound 17476943185 17349313536 3 151 [(247,0),(3,0),(5,0),(2236030508458481,0),(3,0),(7,0),(1444315663004495,0),(3,0),(11528063883933619,0),(13,0),(3,0),(2474501157905665,0),(5,0),(3,0),(10361930521688671,0),(13,0),(3,0),(5,0),(11,0),(3,0),(80985911004462667,0),(3095212134126389,0),(3,0),(22302485611450393,0),(22678375197489107,0),(3,0),(7,0),(5,0),(3,0),(11,0),(53,0),(3,0),(5,0),(7,0),(3,0),(13,0),(22402098527599211,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(173476516565229413,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_247 : safe 17476943185 17349313536 3 247 14 :=
  scan_sound 17476943185 17349313536 3 247 [(13,0),(3,0),(206450862905390503,0),(11,0),(3,0),(7465773860080501,0),(7,0),(3,0),(36294820270123027,0),(5,0),(3,0),(9527320103265121,0),(261644928801010331,0),(3,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 17476943185 17349313536 3 := block (n:=110) (join z_2_2_1_1_13_55 (join z_2_2_1_1_13_151 z_2_2_1_1_13_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_55 : safe 17476943185 17349313536 4 55 30 :=
  scan_sound 17476943185 17349313536 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 17476943185 17349313536 4 := block (n:=30) z_2_2_1_1_14_55 (by decide)
private lemma b_2_2_1_1_15 : barrier 17476943185 17349313536 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 17476943185 17349313536 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 17476943185 17349313536 [] := by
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

private lemma row_2_2_1_1 : certified 329753645 321283584 [53] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 634068879169 (by decide)) (takeCase (fun _ => quick 4369169096285 (by decide)) (takeCase (fun _ => quick 373237298223241 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 15498421315 15107021856 [53] := branch (takeCase (fun _ => quick 450870031195 (by decide)) (takeCase (fun _ => quick 3128534552207 (by decide)) (takeCase (fun _ => quick 377991109687219 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 728425801805 710036720640 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 34236012684835 33371732563488 [53] := branch (takeCase (fun _ => quick 547934969214715 (by decide)) (takeCase (fun _ => quick 50128384152690671 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 1609092596187245 1568471437177344 [53] := branch (takeCase (fun _ => quick 12607885385306165 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [47, 53] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 7584333835 7402909248 [53] := branch (takeCase (fun _ => quick 100063691731 (by decide)) (takeCase (fun _ => quick 14471642345831 (by decide)) (takeCase (fun _ => quick 115127091675307 (by decide)) (takeCase (fun _ => quick 36629898562344671 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 356463690245 348090961932 [53] := branch (takeCase (fun _ => quick 12944973896717 (by decide)) (takeCase (fun _ => quick 163269034546657 (by decide)) (takeCase (fun _ => quick 7786302508065173 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 16753793441515 16360429438080 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 787428291751205 768940337817036 [53] := branch (takeCase (fun _ => quick 29679685949319389 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [47, 53] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 174439678205 170280299520 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 8198664875635 8006721583680 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 385337249154845 376319461939200 [53] := branch (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [47, 53] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 4012112598715 3916460275776 [53] := branch (takeCase (fun _ => quick 115644550190755 (by decide)) (takeCase (fun _ => quick 10143671118074807 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 188569292139605 184155225883884 [53] := branch (takeCase (fun _ => quick 2283465317215853 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [47, 53] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 92278589770445 90078599729664 [53] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [47, 53] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [47, 53] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 47, 53] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 6265319255 6105231360 [53] := branch (takeCase (fun _ => quick 4600355927 (by decide)) (takeCase (fun _ => quick 1444446307291 (by decide)) (takeCase (fun _ => quick 171188428580303 (by decide)) (takeCase (fun _ => quick 189186954561139 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 294470004985 287073066240 [53] := branch (takeCase (fun _ => quick 732676931161 (by decide)) (takeCase (fun _ => quick 62636917727765 (by decide)) (takeCase (fun _ => quick 3453115204472929 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 13840090234295 13492561305600 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 650484241011865 634150508555520 [53] := branch (takeCase (fun _ => quick 6755434845360313 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [47, 53] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 144102342865 140674705920 [53] := branch (takeCase (fun _ => quick 1102486265281 (by decide)) (takeCase (fun _ => quick 60055988482781 (by decide)) (takeCase (fun _ => quick 2024058229449481 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 6772810114655 6614641901280 [53] := branch (takeCase (fun _ => quick 14915969931407 (by decide)) (takeCase (fun _ => quick 3393318158710387 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 318322075388785 310891100083200 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [47, 53] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 3314353885895 3235772620800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 155774632637065 152148725107200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [47, 53] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 76230139375585 74423024663040 [53] := branch (takeCase (fun _ => quick 210446900620465 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [47, 53] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5_1 : certified 1753293205638455 1711729821634560 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [47, 53] := branch (takeCase row_2_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [47, 53] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 47, 53] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 119041065845 116000239104 [53] := branch (takeCase (fun _ => quick 2627312615213 (by decide)) (takeCase (fun _ => quick 212255594248729 (by decide)) (takeCase (fun _ => quick 2300945255185109 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 5594930094715 5454427909536 [53] := branch (takeCase (fun _ => quick 31956274533283 (by decide)) (takeCase (fun _ => quick 284953596010967 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 262961714451605 256360528419840 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [47, 53] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2737944514435 2672838842688 [53] := branch (takeCase (fun _ => quick 64036667090395 (by decide)) (takeCase (fun _ => quick 2686553950236623 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 128683392178445 125679109748892 [53] := branch (takeCase (fun _ => quick 693983173231877 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [47, 53] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 62972723832005 61480126725120 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [47, 53] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4_1 : certified 1448372648136115 1414047748021056 [53] := branch (takeCase (fun _ => quick 69841809575909419 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [47, 53] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [47, 53] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 47, 53] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2261780251055 2204005386240 [53] := branch (takeCase (fun _ => quick 16912333625279 (by decide)) (takeCase (fun _ => quick 790916625182371 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 106303671799585 103634169932160 [53] := branch (takeCase (fun _ => quick 229582258771057 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [47, 53] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 52020945774265 50783957441280 [53] := branch (takeCase (fun _ => quick 186202372105369 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [47, 53] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3_1 : certified 1196481752808095 1168122854707200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [47, 53] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [47, 53] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 47, 53] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 42973824770045 41876103181824 [53] := branch (takeCase (fun _ => quick 830053792747301 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_2 : certified 2019769764192115 1969049268362016 [53] := branch (takeCase (fun _ => quick 7642564049146795 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [47, 53] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 988397969711035 964895210814528 [53] := branch (takeCase (fun _ => quick 46003760863045795 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [47, 53] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [47, 53] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 47, 53] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 816502670630855 795645961297920 [53] := branch (takeCase (fun _ => quick 2945939172287207 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [47, 53] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [47, 53] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 47, 53] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [47, 53] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 47, 53] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [47, 53] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 47, 53] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 47, 53] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_55 : safe 11957908495 11844403200 1 55 48 :=
  scan_sound 11957908495 11844403200 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(142123467457,0),(68666606711,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(81615897557,0),(3,0),(287078979769,0),(7,0),(3,0),(115,0),(304027539041,0),(3,0),(11,0),(5,0),(3,0),(327184972351,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_151 : safe 11957908495 11844403200 1 151 30 :=
  scan_sound 11957908495 11844403200 1 151 [(95,0),(3,0),(5,0),(276654730727,0),(3,0),(7,0),(282108639833,0),(3,0),(83060852317,0),(13,0),(3,0),(62762694583,0),(5,0),(3,0),(404159843881,0),(65,0),(3,0),(5,0),(11,0),(3,0),(157457099029,0),(86158235243,0),(3,0),(113123991727,0),(274737499901,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 11957908495 11844403200 1 := block (n:=78) (join z_3_1_1_1_11_55 z_3_1_1_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_55 : safe 11957908495 11844403200 2 55 48 :=
  scan_sound 11957908495 11844403200 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(5039217357299,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(31539210686891,0),(3,0),(4208835216659,0),(7,0),(3,0),(3802192081211,0),(65,0),(3,0),(11,0),(5,0),(3,0),(51149190624899,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_151 : safe 11957908495 11844403200 2 151 30 :=
  scan_sound 11957908495 11844403200 2 151 [(32560952648699,0),(3,0),(5,0),(22115685381971,0),(3,0),(7,0),(95,0),(3,0),(42265881345371,0),(13,0),(3,0),(56949061259891,0),(5,0),(3,0),(28278686165939,0),(3667166465219,0),(3,0),(5,0),(11,0),(3,0),(845,0),(4148000470571,0),(3,0),(95,0),(65115171763739,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 11957908495 11844403200 2 := block (n:=78) (join z_3_1_1_1_12_55 z_3_1_1_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_55 : safe 11957908495 11844403200 3 55 48 :=
  scan_sound 11957908495 11844403200 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(495261422277193,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4188140867901653,0),(3,0),(575954769454129,0),(7,0),(3,0),(115,0),(508958541742121,0),(3,0),(11,0),(5,0),(3,0),(209954084052151,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_151 : safe 11957908495 11844403200 3 151 30 :=
  scan_sound 11957908495 11844403200 3 151 [(1235,0),(3,0),(5,0),(1658236861447343,0),(3,0),(7,0),(557115625612817,0),(3,0),(8628093599408173,0),(13,0),(3,0),(1224936697324447,0),(5,0),(3,0),(7623625803229441,0),(65,0),(3,0),(5,0),(11,0),(3,0),(13828036838144149,0),(10073743389705707,0),(3,0),(837427670288263,0),(7659905680012301,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 11957908495 11844403200 3 := block (n:=78) (join z_3_1_1_1_13_55 z_3_1_1_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_55 : safe 11957908495 11844403200 4 55 34 :=
  scan_sound 11957908495 11844403200 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(204510829368349979,0),(240734835126045179,0),(3,0),(119224154757073259,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 11957908495 11844403200 4 := block (n:=34) z_3_1_1_1_14_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_15_55 : safe 11957908495 11844403200 5 55 1 :=
  scan_sound 11957908495 11844403200 5 55 [(5,0)] (by decide)
private lemma b_3_1_1_1_15 : barrier 11957908495 11844403200 5 := block (n:=1) z_3_1_1_1_15_55 (by decide)
private lemma b_3_1_1_1_16 : barrier 11957908495 11844403200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 11957908495 11844403200 [] := by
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

private lemma row_3_1_1_1 : certified 225620915 219340800 [53] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 57374705503 (by decide)) (takeCase (fun _ => quick 1464742044611 (by decide)) (takeCase (fun _ => quick 36940423725847 (by decide)) (takeCase (fun _ => quick 407688958719899 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 10604183005 10313587200 [53] := branch (takeCase (fun _ => quick 42923028037 (by decide)) (takeCase (fun _ => quick 313369939409 (by decide)) (takeCase (fun _ => quick 49515684746413 (by decide)) (takeCase (fun _ => quick 9779498984868761 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 498396601235 484743168000 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 23424640258045 22782933465600 [53] := branch (takeCase (fun _ => quick 140758217945893 (by decide)) (takeCase (fun _ => quick 9959485526570801 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 1100958092128115 1070797877452800 [53] := branch (takeCase (fun _ => quick 6908173287752939 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [47, 53] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 5189281045 5053977600 [53] := branch (takeCase (fun _ => quick 10612076173 (by decide)) (takeCase (fun _ => quick 2438391595001 (by decide)) (takeCase (fun _ => quick 57162934479157 (by decide)) (takeCase (fun _ => quick 5195142297050369 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 243896209115 237642238400 [53] := branch (takeCase (fun _ => quick 242800583939 (by decide)) (takeCase (fun _ => quick 53752081363863 (by decide)) (takeCase (fun _ => quick 295870815226331 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 11463121828405 11169290496000 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 538766725935035 524956758603200 [53] := branch (takeCase (fun _ => quick 2837543271131171 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [47, 53] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 119353464035 116250624000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 5609612809645 5466201216000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 263651802053315 256913879040000 [53] := branch (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [47, 53] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2745129672805 2673773491200 [53] := branch (takeCase (fun _ => quick 17562298083517 (by decide)) (takeCase (fun _ => quick 928806776217449 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 129021094621835 125723057700800 [53] := branch (takeCase (fun _ => quick 641371038273491 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [47, 53] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 63137982474515 61496799436800 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [47, 53] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6_1 : certified 1452173596913845 1414426396185600 [53] := branch (takeCase (fun _ => quick 6111285715208173 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [47, 53] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [47, 53] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 47, 53] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 4286797385 4178442240 [53] := branch (takeCase (fun _ => quick 19939332617 (by decide)) (takeCase (fun _ => quick 1110895787269 (by decide)) (takeCase (fun _ => quick 36968417960849 (by decide)) (takeCase (fun _ => quick 29796662110573 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 201479477095 196473836160 [53] := branch (takeCase (fun _ => quick 1676870832199 (by decide)) (takeCase (fun _ => quick 87434322556811 (by decide)) (takeCase (fun _ => quick 4343376727358527 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 9469535423465 9234357350400 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 445068164902855 434014882519680 [53] := branch (takeCase (fun _ => quick 2786542497499879 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [47, 53] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 98596339855 96278273280 [53] := branch (takeCase (fun _ => quick 666901536991 (by decide)) (takeCase (fun _ => quick 10485479295299 (by decide)) (takeCase (fun _ => quick 961621776778903 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 4634027973185 4527084641520 [53] := branch (takeCase (fun _ => quick 33627648824369 (by decide)) (takeCase (fun _ => quick 1395796553765197 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 217799314739695 212774983948800 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [47, 53] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 2267715816665 2214574387200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 106582643383255 104131133164800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [47, 53] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 52157463783295 50935385007360 [53] := branch (takeCase (fun _ => quick 277457243931631 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [47, 53] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5_1 : certified 1199621667015785 1171514029271040 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [47, 53] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [47, 53] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 47, 53] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 81449150315 79401369600 [53] := branch (takeCase (fun _ => quick 404176818419 (by decide)) (takeCase (fun _ => quick 7809634517383 (by decide)) (takeCase (fun _ => quick 1700172922251851 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 3828110064805 3733518566400 [53] := branch (takeCase (fun _ => quick 8885757097597 (by decide)) (takeCase (fun _ => quick 877769938887209 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 179921173045835 175477026816000 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [47, 53] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1873330457245 1829539891200 [53] := branch (takeCase (fun _ => quick 17892202095493 (by decide)) (takeCase (fun _ => quick 272883801114641 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 88046531490515 86026490300800 [53] := branch (takeCase (fun _ => quick 766577394192779 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [47, 53] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 43086600516635 42082725888000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_2 : certified 2025070224281845 1978764840192000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [47, 53] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 990991811882605 967906003814400 [53] := branch (takeCase (fun _ => quick 93558136784437 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [47, 53] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [47, 53] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 47, 53] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1547533855985 1508636989440 [53] := branch (takeCase (fun _ => quick 13722784577441 (by decide)) (takeCase (fun _ => quick 253368356503357 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 72734091231295 70937368440960 [53] := branch (takeCase (fun _ => quick 63247877189167 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [47, 53] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 35593278687655 34761510631680 [53] := branch (takeCase (fun _ => quick 355536291029767 (by decide)) (takeCase (fun _ => quick 14829409891790027 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 1672884098319785 1634515197827120 [53] := branch (takeCase (fun _ => quick 3425323723309673 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [47, 53] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 818645409816065 799577604403200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [47, 53] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [47, 53] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 47, 53] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 29403143263715 28664113766400 [53] := branch (takeCase (fun _ => quick 172416258217979 (by decide)) (takeCase (fun _ => quick 1814608794049903 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 1381947733394605 1347810516057600 [53] := branch (takeCase (fun _ => quick 11976546776298997 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [47, 53] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 676272295065445 660468954700800 [53] := branch (takeCase (fun _ => quick 5168158476239293 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [47, 53] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [47, 53] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 47, 53] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 558659722010585 544618172528640 [53] := branch (takeCase (fun _ => quick 1993425084011897 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [47, 53] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [47, 53] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 47, 53] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [47, 53] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 47, 53] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [47, 53] := branch (capEnd (by decide))

private lemma row_3_8_2 : certified 98692588762848665 94378263678563760 [47, 53] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 47, 53] := branch (takeCase row_3_8_1 (takeCase row_3_8_2 (capEnd (by decide))))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [47, 53] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 47, 53] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 47, 53] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_55 : safe 155452810435 153982218240 1 55 48 :=
  scan_sound 155452810435 153982218240 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(1403957505157,0),(3267798790547,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1859898611945,0),(3,0),(3536171803741,0),(7,0),(3,0),(115,0),(2593536476837,0),(3,0),(11,0),(5,0),(3,0),(385668220027,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_151 : safe 155452810435 153982218240 1 151 30 :=
  scan_sound 155452810435 153982218240 1 151 [(95,0),(3,0),(5,0),(3869356995779,0),(3,0),(7,0),(76697896061,0),(3,0),(2638895266705,0),(13,0),(3,0),(1031760626131,0),(5,0),(3,0),(4883722068877,0),(65,0),(3,0),(5,0),(11,0),(3,0),(2640101409577,0),(2341797968471,0),(3,0),(2960202324139,0),(4018386214577,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_4_1_1_1_11 : barrier 155452810435 153982218240 1 := block (n:=78) (join z_4_1_1_1_11_55 z_4_1_1_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_55 : safe 155452810435 153982218240 2 55 48 :=
  scan_sound 155452810435 153982218240 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(364419151772159,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(133086805349015,0),(3,0),(19315441070495,0),(7,0),(3,0),(442881455684711,0),(65,0),(3,0),(11,0),(5,0),(3,0),(373407400733903,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_151 : safe 155452810435 153982218240 2 151 30 :=
  scan_sound 155452810435 153982218240 2 151 [(371850391161383,0),(3,0),(5,0),(734016491085023,0),(3,0),(7,0),(95,0),(3,0),(460129975886087,0),(13,0),(3,0),(251563242597503,0),(5,0),(3,0),(273893518932671,0),(7157709741071,0),(3,0),(5,0),(11,0),(3,0),(845,0),(1026171337140503,0),(3,0),(95,0),(336431412702407,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_4_1_1_1_12 : barrier 155452810435 153982218240 2 := block (n:=78) (join z_4_1_1_1_12_55 z_4_1_1_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_13_55 : safe 155452810435 153982218240 3 55 48 :=
  scan_sound 155452810435 153982218240 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(30866510814908461,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(36638018684076521,0),(3,0),(57566510226196405,0),(7,0),(3,0),(115,0),(57049743176473997,0),(3,0),(11,0),(5,0),(3,0),(55472784460847827,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_13_151 : safe 155452810435 153982218240 3 151 30 :=
  scan_sound 155452810435 153982218240 3 151 [(1235,0),(3,0),(5,0),(101949897085322411,0),(3,0),(7,0),(93520175105800469,0),(3,0),(15269827579689121,0),(13,0),(3,0),(41694915485522779,0),(5,0),(3,0),(176302651788696517,0),(65,0),(3,0),(5,0),(11,0),(3,0),(46120414679691433,0),(118789472016148439,0),(3,0),(119111221524983011,0),(128257181481419777,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_4_1_1_1_13 : barrier 155452810435 153982218240 3 := block (n:=78) (join z_4_1_1_1_13_55 z_4_1_1_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_14_55 : safe 155452810435 153982218240 4 55 10 :=
  scan_sound 155452810435 153982218240 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_4_1_1_1_14 : barrier 155452810435 153982218240 4 := block (n:=10) z_4_1_1_1_14_55 (by decide)
private lemma b_4_1_1_1_15 : barrier 155452810435 153982218240 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_4_1_1_1_16 : barrier 155452810435 153982218240 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_4_1_1_1_1 : certified 155452810435 153982218240 [] := by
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

private lemma row_4_1_1_1 : certified 2933071895 2851522560 [53] := branch (takeCase row_4_1_1_1_1 (takeCase (fun _ => quick 666386791963 (by decide)) (takeCase (fun _ => quick 52549498441487 (by decide)) (takeCase (fun _ => quick 3404303743593139 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 137854379065 134080967040 [53] := branch (takeCase (fun _ => quick 758423958553 (by decide)) (takeCase (fun _ => quick 66730975221461 (by decide)) (takeCase (fun _ => quick 1947494402215201 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 6479155816055 6301864857600 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 304520323354585 296187707713920 [53] := branch (takeCase (fun _ => quick 2049455339835001 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [47, 53] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 67460653585 65703832320 [53] := branch (takeCase (fun _ => quick 263095012993 (by decide)) (takeCase (fun _ => quick 29010850605725 (by decide)) (takeCase (fun _ => quick 1303019980335049 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 3170650718495 3089448948880 [53] := branch (takeCase (fun _ => quick 11607077213903 (by decide)) (takeCase (fun _ => quick 1252716580226579 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 149020583769265 145205469427200 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [47, 53] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1551595032455 1511306956800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 72924966525385 71062912531200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [47, 53] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 35686685746465 34760178819840 [53] := branch (takeCase (fun _ => quick 205841108046193 (by decide)) (takeCase (fun _ => quick 3201689075430605 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2 : certified 1677274230083855 1634452574924560 [53] := branch (takeCase (fun _ => quick 3155093976752927 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [47, 53] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 820793772168695 799484231669760 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [47, 53] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [47, 53] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 47, 53] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 55728366005 54321504768 [53] := branch (takeCase (fun _ => quick 2234278868717 (by decide)) (takeCase (fun _ => quick 69514236133081 (by decide)) (takeCase (fun _ => quick 1005695713840277 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2619233202235 2554242422112 [53] := branch (takeCase (fun _ => quick 127298985625315 (by decide)) (takeCase (fun _ => quick 4104900743591159 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 123103960505045 120050525537280 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [47, 53] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1281752418115 1251658005696 [53] := branch (takeCase (fun _ => quick 11899670372635 (by decide)) (takeCase (fun _ => quick 3394933579229135 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 60242363651405 58854002476164 [53] := branch (takeCase (fun _ => quick 1547741891369333 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [47, 53] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 29480305616645 28790397527040 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 1385574363982315 1353748483719360 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [47, 53] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 678047029182835 662181406517952 [53] := branch (takeCase (fun _ => quick 1324768501918699 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [47, 53] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [47, 53] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 47, 53] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 1058838954095 1032251166720 [53] := branch (takeCase (fun _ => quick 5888685077759 (by decide)) (takeCase (fun _ => quick 391100582207203 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 49765430842465 48537310068480 [53] := branch (takeCase (fun _ => quick 264438144038449 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [47, 53] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 24353295944185 23784787299840 [53] := branch (takeCase (fun _ => quick 228230943980377 (by decide)) (takeCase (fun _ => quick 7316467891511573 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 1144604909376695 1118380519494560 [53] := branch (takeCase (fun _ => quick 2640109198492919 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [47, 53] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 560125806716255 547093118361600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [47, 53] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [47, 53] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 47, 53] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 20117940127805 19612914743808 [53] := branch (takeCase (fun _ => quick 336763508946149 (by decide)) (takeCase (fun _ => quick 30839706280712689 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 945543186006835 922215595349472 [53] := branch (takeCase (fun _ => quick 6081483092826475 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [47, 53] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 462712622939515 451914243888576 [53] := branch (takeCase (fun _ => quick 11041150470975715 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [47, 53] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [47, 53] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 47, 53] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 382240862428295 372645522708480 [53] := branch (takeCase (fun _ => quick 1307073428389415 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [47, 53] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [47, 53] := branch (capEnd (by decide))

private lemma row_4_5_4 : certified 98951586663086495 94636759348190640 [47, 53] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 47, 53] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (takeCase row_4_5_4 (capEnd (by decide))))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [47, 53] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [47, 53] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 47, 53] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [47, 53] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [47, 53] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 47, 53] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [47, 53] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 47, 53] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 47, 53] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 38129934635 37069885440 [53] := branch (takeCase (fun _ => quick 145629764915 (by decide)) (takeCase (fun _ => quick 7381053797575 (by decide)) (takeCase (fun _ => quick 476808891811979 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1792106927845 1743056904960 [53] := branch (takeCase (fun _ => quick 17646569634877 (by decide)) (takeCase (fun _ => quick 89794527594473 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 84229025608715 81924446822400 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [47, 53] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 876988496605 854151943680 [53] := branch (takeCase (fun _ => quick 2483889463621 (by decide)) (takeCase (fun _ => quick 238000704488657 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 41218459340435 40162936185120 [53] := branch (takeCase (fun _ => quick 156175922251787 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 1937267589000445 1887675795532800 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [47, 53] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 20170735421915 19647039283200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 948024564830005 923820159628800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [47, 53] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 463926914704045 451883448092160 [53] := branch (takeCase (fun _ => quick 2202719768475637 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [47, 53] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [47, 53] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 47, 53] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 724468758065 706181317632 [53] := branch (takeCase (fun _ => quick 36576911606369 (by decide)) (takeCase (fun _ => quick 67977218219773 (by decide)) (takeCase (fun _ => quick 17077679541671081 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 34050031629055 33205234039488 [53] := branch (takeCase (fun _ => quick 1631521805478127 (by decide)) (takeCase (fun _ => quick 40886378089708115 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 1600351486565585 1560660711966720 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [47, 53] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 16662781435495 16271594527104 [53] := branch (takeCase (fun _ => quick 591006072442951 (by decide)) (takeCase (fun _ => quick 18726554876315147 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 783150727468265 765103934326536 [53] := branch (takeCase (fun _ => quick 35468076143224121 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [47, 53] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 383243973016385 374276098344960 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [47, 53] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [47, 53] := branch (capEnd (by decide))

private lemma row_5_2_6 : certified 99211264248730985 94871532503284488 [47, 53] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 47, 53] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (takeCase row_5_2_6 (capEnd (by decide))))))))

private lemma row_5_3_1_1 : certified 13764906403235 13419298529280 [53] := branch (takeCase (fun _ => quick 6571322989115 (by decide)) (takeCase (fun _ => quick 5086139407548079 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 646950600952045 630986599595520 [53] := branch (takeCase (fun _ => quick 2536836926675893 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [47, 53] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 316592847274405 309203003612160 [53] := branch (takeCase (fun _ => quick 2763115070157181 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [47, 53] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [47, 53] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [47, 53] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 47, 53] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 261533221661465 254968525550592 [53] := branch (takeCase (fun _ => quick 679368608035385 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [47, 53] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [47, 53] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [47, 53] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 47, 53] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [47, 53] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [47, 53] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 47, 53] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [47, 53] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 47, 53] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [47, 53] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 47, 53] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 47, 53] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 495689150255 481908602880 [53] := branch (takeCase (fun _ => quick 1595739046463 (by decide)) (takeCase (fun _ => quick 162918853103395 (by decide)) (takeCase (fun _ => quick 11719024945171703 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 23297390061985 22659744097920 [53] := branch (takeCase (fun _ => quick 115042977978097 (by decide)) (takeCase (fun _ => quick 1400661621174989 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 1094977332913295 1065018012364800 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [47, 53] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 11400850455865 11103977391360 [53] := branch (takeCase (fun _ => quick 105802222685209 (by decide)) (takeCase (fun _ => quick 4229678528357333 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 535839971425655 522118270256240 [53] := branch (takeCase (fun _ => quick 2474864714967767 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [47, 53] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 262219560484895 255411559526400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [47, 53] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [47, 53] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [47, 53] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 47, 53] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 9418093854845 9180358884864 [53] := branch (takeCase (fun _ => quick 489249118160549 (by decide)) (takeCase (fun _ => quick 22744649715280561 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 442650411177715 431668125065376 [53] := branch (takeCase (fun _ => quick 17513569492685995 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [47, 53] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 216616158661435 211530769305408 [53] := branch (takeCase (fun _ => quick 10580879721594787 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [47, 53] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [47, 53] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [47, 53] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 47, 53] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 178943783242055 174450914242560 [53] := branch (takeCase (fun _ => quick 1779636022880615 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [47, 53] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [47, 53] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 47, 53] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [47, 53] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 47, 53] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [47, 53] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 47, 53] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [47, 53] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 47, 53] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 47, 53] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 6443958953315 6264811929600 [53] := branch (takeCase (fun _ => quick 17396784352379 (by decide)) (takeCase (fun _ => quick 1106079367188463 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 302866070805805 294576677606400 [53] := branch (takeCase (fun _ => quick 2202558172698997 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [47, 53] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 148211055926245 144351708211200 [53] := branch (takeCase (fun _ => quick 1553503637836093 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [47, 53] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [47, 53] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 47, 53] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 122435220112985 119344667258880 [53] := branch (takeCase (fun _ => quick 123415774338809 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [47, 53] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [47, 53] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 47, 53] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [47, 53] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 47, 53] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [47, 53] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 47, 53] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [47, 53] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 47, 53] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 47, 53] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 83771466393095 81442555176960 [53] := branch (takeCase (fun _ => quick 247058934617255 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [47, 53] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2_1 : certified 1926743727041185 1876572208869120 [53] := branch (takeCase (fun _ => quick 9805625345102833 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [47, 53] := branch (takeCase row_8_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [47, 53] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 47, 53] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1591657861468805 1551480676121088 [53] := branch (takeCase (fun _ => quick 45936316740973469 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [47, 53] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [47, 53] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 47, 53] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [47, 53] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 47, 53] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [47, 53] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 47, 53] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 47, 53] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 1089029063110235 1058753217392640 [53] := branch (takeCase (fun _ => quick 10940213109794435 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [47, 53] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [47, 53] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 47, 53] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [47, 53] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 47, 53] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [47, 53] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 47, 53] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 47, 53] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [47, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [47, 53] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 47, 53] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [47, 53] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 47, 53] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3_1 : certified 108740710493113465 103801930022565120 [47, 53] := branch (capEnd (by decide))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 47, 53] := branch (takeCase row_10_3_1 (capEnd (by decide)))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 47, 53] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [47, 53] := branch (capEnd (by decide))

private lemma row_11_1_2 : certified 90065020602329435 85892273818209600 [47, 53] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 47, 53] := branch (takeCase row_11_1_1 (takeCase row_11_1_2 (capEnd (by decide))))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [47, 53] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 47, 53] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 47, 53] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [47, 53] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 47, 53] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 47, 53] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 47, 53] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 47, 53] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 47, 53] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 47, 53] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def start : Finset ℕ := {1,3,5,13,15,19,23,39,47}
private lemma initial : band start 50 := by
  intro i lo hi
  change i+50 ≤ 165 at hi
  have u : i ≤ 115 := by omega
  interval_cases i
  · exact ⟨{3,47},by decide,by decide⟩
  · exact ⟨{1,3,47},by decide,by decide⟩
  · exact ⟨{5,47},by decide,by decide⟩
  · exact ⟨{1,5,47},by decide,by decide⟩
  · exact ⟨{15,39},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{1,3,5,47},by decide,by decide⟩
  · exact ⟨{3,15,39},by decide,by decide⟩
  · exact ⟨{19,39},by decide,by decide⟩
  · exact ⟨{1,19,39},by decide,by decide⟩
  · exact ⟨{13,47},by decide,by decide⟩
  · exact ⟨{1,13,47},by decide,by decide⟩
  · exact ⟨{15,47},by decide,by decide⟩
  · exact ⟨{1,15,47},by decide,by decide⟩
  · exact ⟨{1,3,13,47},by decide,by decide⟩
  · exact ⟨{3,15,47},by decide,by decide⟩
  · exact ⟨{19,47},by decide,by decide⟩
  · exact ⟨{1,19,47},by decide,by decide⟩
  · exact ⟨{1,5,15,47},by decide,by decide⟩
  · exact ⟨{3,19,47},by decide,by decide⟩
  · exact ⟨{23,47},by decide,by decide⟩
  · exact ⟨{1,23,47},by decide,by decide⟩
  · exact ⟨{1,5,19,47},by decide,by decide⟩
  · exact ⟨{3,23,47},by decide,by decide⟩
  · exact ⟨{1,3,23,47},by decide,by decide⟩
  · exact ⟨{5,23,47},by decide,by decide⟩
  · exact ⟨{1,5,23,47},by decide,by decide⟩
  · exact ⟨{15,23,39},by decide,by decide⟩
  · exact ⟨{1,15,23,39},by decide,by decide⟩
  · exact ⟨{13,19,47},by decide,by decide⟩
  · exact ⟨{1,13,19,47},by decide,by decide⟩
  · exact ⟨{15,19,47},by decide,by decide⟩
  · exact ⟨{1,15,19,47},by decide,by decide⟩
  · exact ⟨{13,23,47},by decide,by decide⟩
  · exact ⟨{1,13,23,47},by decide,by decide⟩
  · exact ⟨{15,23,47},by decide,by decide⟩
  · exact ⟨{39,47},by decide,by decide⟩
  · exact ⟨{1,39,47},by decide,by decide⟩
  · exact ⟨{3,15,23,47},by decide,by decide⟩
  · exact ⟨{3,39,47},by decide,by decide⟩
  · exact ⟨{1,3,39,47},by decide,by decide⟩
  · exact ⟨{5,39,47},by decide,by decide⟩
  · exact ⟨{1,5,39,47},by decide,by decide⟩
  · exact ⟨{1,3,19,23,47},by decide,by decide⟩
  · exact ⟨{3,5,39,47},by decide,by decide⟩
  · exact ⟨{1,3,5,39,47},by decide,by decide⟩
  · exact ⟨{15,19,23,39},by decide,by decide⟩
  · exact ⟨{1,15,19,23,39},by decide,by decide⟩
  · exact ⟨{13,15,23,47},by decide,by decide⟩
  · exact ⟨{13,39,47},by decide,by decide⟩
  · exact ⟨{1,13,39,47},by decide,by decide⟩
  · exact ⟨{15,39,47},by decide,by decide⟩
  · exact ⟨{1,15,39,47},by decide,by decide⟩
  · exact ⟨{1,3,13,39,47},by decide,by decide⟩
  · exact ⟨{3,15,39,47},by decide,by decide⟩
  · exact ⟨{19,39,47},by decide,by decide⟩
  · exact ⟨{1,19,39,47},by decide,by decide⟩
  · exact ⟨{1,5,15,39,47},by decide,by decide⟩
  · exact ⟨{3,19,39,47},by decide,by decide⟩
  · exact ⟨{23,39,47},by decide,by decide⟩
  · exact ⟨{1,23,39,47},by decide,by decide⟩
  · exact ⟨{1,5,19,39,47},by decide,by decide⟩
  · exact ⟨{3,23,39,47},by decide,by decide⟩
  · exact ⟨{1,3,23,39,47},by decide,by decide⟩
  · exact ⟨{5,23,39,47},by decide,by decide⟩
  · exact ⟨{1,5,23,39,47},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 47, 53, 57, 65, 69, 95, 115, 141, 159, 195, 235, 247, 265, 285, 299, 345, 437, 611, 689, 705, 741, 795, 893, 897, 1007, 1081, 1219, 1235, 1311, 1495, 1833, 2067, 2185, 2491, 2679, 3021, 3055, 3243, 3445, 3657, 3705, 4465, 4485, 5035, 5405, 5681, 6095, 6555, 7473, 9165, 10335, 11609, 12455, 13091, 13395, 14053, 15105, 15847, 16215, 17043, 18285, 20539, 23161, 28405, 32383, 34827, 37365, 39273, 42159, 47329, 47541, 57293, 58045, 61617, 65455, 69483, 70265, 79235, 85215, 97149, 102695, 115805, 141987, 161915, 171879, 174135, 196365, 210795, 236645, 237705, 267007, 286465, 301093, 308085, 347415, 485745, 615277, 709935, 744809, 801021, 859395, 903279, 1088567, 1335035, 1505465, 1845831, 2234427, 3076385, 3265701, 3724045, 4005105, 4516395, 5442835, 9229155, 11172135, 14151371, 16328505, 42454113, 70756855]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 212270565 47 50 205767195 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*47^g*53^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*47^g*53^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 47 g*geomSum 53 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 212270565 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 47)) (Nat.le_self_pow hh.ne' 53))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 55^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 55^8 ≤ m := by
      rw [show 55^8=55^7*55 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 212270565*55^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 55 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 55) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=47) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*47^g*53^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*47^g) (53^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (47^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 47),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 212270565 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*47^(g-1)*53^(h-1)*m
  have en : 3*N*m = 212270565*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (42454113*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 212270565*M = 42454113*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (42454113*M) := (show Odd 42454113 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 53 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (47, 1, false), (53, 1, false)] 55 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*47^e5*53^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := caseK
