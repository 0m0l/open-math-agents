import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private lemma z_1_1_1_1_11_63 : safe 71040905 69995520 1 63 37 :=
  scan_sound 71040905 69995520 1 63 [(3,0),(5,0),(366057631,73),(3,0),(764224763,66),(450264757,62),(3,0),(7,0),(479860819,53),(3,0),(186198095,48),(5,0),(3,0),(97200869,41),(7,0),(3,0),(5,0),(848310973,35),(3,0),(1204194521,33),(65,0),(3,0),(497682455,29),(1165901809,28),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1503080419,21),(3,0),(836094815,19),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 71040905 69995520 1 := block (n:=37) z_1_1_1_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_63 : safe 71040905 69995520 2 63 37 :=
  scan_sound 71040905 69995520 2 63 [(3,0),(5,0),(0,0),(3,0),(60370759597,0),(24581115661,0),(3,0),(7,0),(85459617469,0),(3,0),(95,0),(5,0),(3,0),(91728097645,0),(7,0),(3,0),(5,0),(3080466397,0),(3,0),(84230948197,0),(120000124141,0),(3,0),(65,0),(110136510229,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(67604249245,0),(3,0),(14509133557,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 71040905 69995520 2 := block (n:=37) z_1_1_1_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_63 : safe 71040905 69995520 3 63 37 :=
  scan_sound 71040905 69995520 3 63 [(3,0),(5,0),(0,0),(3,0),(4630607743595,0),(2665,0),(3,0),(7,0),(309415222579,0),(3,0),(65,0),(5,0),(3,0),(9965768891189,0),(7,0),(3,0),(5,0),(1043536226557,0),(3,0),(620660100353,0),(65,0),(3,0),(1728000717647,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5801790886627,0),(3,0),(10145152531751,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 71040905 69995520 3 := block (n:=37) z_1_1_1_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_63 : safe 71040905 69995520 4 63 37 :=
  scan_sound 71040905 69995520 4 63 [(3,0),(5,0),(0,0),(3,0),(25179454469821,0),(329024689942909,0),(3,0),(7,0),(44818373428189,0),(3,0),(462185456864461,0),(5,0),(3,0),(698711400245821,0),(7,0),(3,0),(5,0),(764930551981597,0),(3,0),(204091697075821,0),(1578822903950653,0),(3,0),(1773040483373485,0),(497945058471373,0),(3,0),(1896377337116893,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2852264996948893,0),(3,0),(305,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 71040905 69995520 4 := block (n:=37) z_1_1_1_1_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_63 : safe 71040905 69995520 5 63 34 :=
  scan_sound 71040905 69995520 5 63 [(3,0),(5,0),(0,0),(3,0),(11473110773576411,0),(20434651688570773,0),(3,0),(7,0),(5956879199178259,0),(3,0),(95,0),(5,0),(3,0),(74132733994510469,0),(7,0),(3,0),(5,0),(92873010886733629,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(305,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 71040905 69995520 5 := block (n:=34) z_1_1_1_1_15_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_63 : safe 71040905 69995520 6 63 1 :=
  scan_sound 71040905 69995520 6 63 [(3,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 71040905 69995520 6 := block (n:=1) z_1_1_1_1_16_63 (by decide)
private lemma row_1_1_1_1_1 : certified 71040905 69995520 [] := by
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

private lemma row_1_1_1_1 : certified 1164605 1128960 [61] := branch (takeCase row_1_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 725996917 (by decide)) (takeCase (fun _ => quick 976016651161 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 851723290252945 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_63 : safe 2912677105 2871482880 1 63 39 :=
  scan_sound 2912677105 2871482880 1 63 [(3,0),(5,0),(0,0),(3,0),(14163685507,0),(26661910445,0),(3,0),(7,0),(18428736539,0),(3,0),(9624998839,0),(5,0),(3,0),(2936329309,0),(7,0),(3,0),(5,0),(25973891189,0),(3,0),(6647337265,0),(65,0),(3,0),(56544325183,0),(48341279369,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(70213632299,0),(3,0),(51024932935,0),(7,0),(3,0),(115,0),(64515607199,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2912677105 2871482880 1 := block (n:=39) z_1_1_1_2_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_63 : safe 2912677105 2871482880 2 63 39 :=
  scan_sound 2912677105 2871482880 2 63 [(3,0),(5,0),(0,0),(3,0),(800421102053,0),(1136386795589,0),(3,0),(7,0),(3474814794869,0),(3,0),(95,0),(5,0),(3,0),(3391389781925,0),(7,0),(3,0),(5,0),(189507374741,0),(3,0),(2134220124893,0),(5279917400357,0),(3,0),(65,0),(550825100045,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3191385337685,0),(3,0),(1969520944109,0),(7,0),(3,0),(449123974085,0),(65,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2912677105 2871482880 2 := block (n:=39) z_1_1_1_2_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_63 : safe 2912677105 2871482880 3 63 39 :=
  scan_sound 2912677105 2871482880 3 63 [(3,0),(5,0),(0,0),(3,0),(126133232130163,0),(2665,0),(3,0),(7,0),(261245422841339,0),(3,0),(65,0),(5,0),(3,0),(305639807233069,0),(7,0),(3,0),(5,0),(101923568905397,0),(3,0),(361919122030873,0),(65,0),(3,0),(504542656259767,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(436323343166507,0),(3,0),(527200970779855,0),(7,0),(3,0),(115,0),(431095412742359,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2912677105 2871482880 3 := block (n:=39) z_1_1_1_2_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_63 : safe 2912677105 2871482880 4 63 39 :=
  scan_sound 2912677105 2871482880 4 63 [(3,0),(5,0),(0,0),(3,0),(7122987521191541,0),(13470892501379381,0),(3,0),(7,0),(16622676664943765,0),(3,0),(24539467305644549,0),(5,0),(3,0),(18789299526172661,0),(7,0),(3,0),(5,0),(653503408755413,0),(3,0),(26533166138756261,0),(45062141690981621,0),(3,0),(17811205294565861,0),(2033168012268293,0),(3,0),(81696106616585621,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(111326584771769429,0),(3,0),(305,0),(7,0),(3,0),(52618995208171061,0),(205,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2912677105 2871482880 4 := block (n:=39) z_1_1_1_2_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_63 : safe 2912677105 2871482880 5 63 4 :=
  scan_sound 2912677105 2871482880 5 63 [(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 2912677105 2871482880 5 := block (n:=4) z_1_1_1_2_15_63 (by decide)
private lemma b_1_1_1_2_16 : barrier 2912677105 2871482880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2912677105 2871482880 [] := by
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

private lemma row_1_1_1_2 : certified 47748805 46314240 [61] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1929675550829 (by decide)) (takeCase (fun _ => quick 58550752729841 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 1957701005 1898910720 [61] := branch (takeCase (fun _ => quick 3104436301 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 29212212796069 (by decide)) (takeCase (fun _ => quick 88793042492041 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 80265741205 77855366400 [61] := branch (takeCase (fun _ => quick 679084250501 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1424027761377821 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 3290895389405 3192070049280 [61] := branch (takeCase (fun _ => quick 15437417829373 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 134926710965605 130874872047360 [61] := branch (takeCase (fun _ => quick 1338324489999797 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [41, 61] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_63 : safe 1633940815 1612813440 1 63 46 :=
  scan_sound 1633940815 1612813440 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(23064315529,0),(5,0),(3,0),(16399155043,0),(7,0),(3,0),(5,0),(1997822795,0),(3,0),(26618699407,0),(65,0),(3,0),(31275855361,0),(25523227703,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(40116584981,1),(3,0),(6339905017,0),(7,0),(3,0),(115,0),(28067081633,0),(3,0),(11,0),(5,0),(3,0),(25707117823,0),(95,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1633940815 1612813440 1 := block (n:=46) z_1_1_2_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_63 : safe 1633940815 1612813440 2 63 46 :=
  scan_sound 1633940815 1612813440 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(2278821452699,0),(7,0),(3,0),(5,0),(2347282673579,0),(3,0),(1704406943843,0),(3151105862171,0),(3,0),(65,0),(543349823795,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(952028200043,0),(3,0),(145795022675,0),(7,0),(3,0),(4587729725819,0),(65,0),(3,0),(11,0),(5,0),(3,0),(5261771800643,0),(5639231042363,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1633940815 1612813440 2 := block (n:=46) z_1_1_2_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_63 : safe 1633940815 1612813440 3 63 46 :=
  scan_sound 1633940815 1612813440 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(157653404394643,0),(7,0),(3,0),(5,0),(268365871369739,0),(3,0),(334261924773031,0),(65,0),(3,0),(347241801681289,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(50413808768789,0),(3,0),(342680954835313,0),(7,0),(3,0),(115,0),(591254029169513,0),(3,0),(11,0),(5,0),(3,0),(140566715420023,0),(1235,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1633940815 1612813440 3 := block (n:=46) z_1_1_2_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_63 : safe 1633940815 1612813440 4 63 46 :=
  scan_sound 1633940815 1612813440 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(14795077000262843,0),(5,0),(3,0),(20387625880161227,0),(7,0),(3,0),(5,0),(10003540717174379,0),(3,0),(15449736192990107,0),(22144583377816139,0),(3,0),(3946131148303451,0),(42741952108663739,0),(3,0),(39048128814646571,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(80447063765039339,0),(3,0),(305,0),(7,0),(3,0),(10747838290082699,0),(205,0),(3,0),(11,0),(5,0),(3,0),(70115593203988187,0),(25951390757102987,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1633940815 1612813440 4 := block (n:=46) z_1_1_2_1_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_63 : safe 1633940815 1612813440 5 63 7 :=
  scan_sound 1633940815 1612813440 5 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1633940815 1612813440 5 := block (n:=7) z_1_1_2_1_15_63 (by decide)
private lemma b_1_1_2_1_16 : barrier 1633940815 1612813440 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1633940815 1612813440 [] := by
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

private lemma row_1_1_2_1 : certified 26785915 26013120 [61] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 271693206611 (by decide)) (takeCase (fun _ => quick 7170769524047 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_63 : safe 66991573415 66163751360 1 63 48 :=
  scan_sound 66991573415 66163751360 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(99959056481,0),(5,0),(3,0),(282344494763,0),(7,0),(3,0),(5,0),(198214983635,0),(3,0),(557737476983,0),(65,0),(3,0),(426289322009,0),(887319623903,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1557815091213,0),(3,0),(776083111505,0),(7,0),(3,0),(115,0),(1056618435513,0),(3,0),(11,0),(5,0),(3,0),(858705568103,0),(95,0),(3,0),(5,0),(1403259404751,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_159 : safe 66991573415 66163751360 1 159 2 :=
  scan_sound 66991573415 66163751360 1 159 [(3,0),(7,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 66991573415 66163751360 1 := block (n:=50) (join z_1_1_2_2_11_63 z_1_1_2_2_11_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_63 : safe 66991573415 66163751360 2 63 48 :=
  scan_sound 66991573415 66163751360 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(105504916676963,0),(7,0),(3,0),(5,0),(52727323021747,0),(3,0),(46817620905067,0),(100998045278563,0),(3,0),(65,0),(62188591272379,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(184193186577907,0),(3,0),(53484417802395,0),(7,0),(3,0),(137045610235651,0),(65,0),(3,0),(11,0),(5,0),(3,0),(9690892978059,0),(66423313126147,0),(3,0),(5,0),(203714907065563,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_159 : safe 66991573415 66163751360 2 159 2 :=
  scan_sound 66991573415 66163751360 2 159 [(3,0),(7,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 66991573415 66163751360 2 := block (n:=50) (join z_1_1_2_2_12_63 z_1_1_2_2_12_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_63 : safe 66991573415 66163751360 3 63 48 :=
  scan_sound 66991573415 66163751360 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(729847139594843,0),(7,0),(3,0),(5,0),(5458785411601939,0),(3,0),(2897713813866575,0),(65,0),(3,0),(13399474983020129,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(19269666138311949,0),(3,0),(7541395070713865,0),(7,0),(3,0),(115,0),(4800314639120193,0),(3,0),(11,0),(5,0),(3,0),(3931044805459103,0),(1235,0),(3,0),(5,0),(35574050510257879,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_159 : safe 66991573415 66163751360 3 159 2 :=
  scan_sound 66991573415 66163751360 3 159 [(3,0),(7,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 66991573415 66163751360 3 := block (n:=50) (join z_1_1_2_2_13_63 z_1_1_2_2_13_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_63 : safe 66991573415 66163751360 4 63 12 :=
  scan_sound 66991573415 66163751360 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(21407739835225859,0),(5,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 66991573415 66163751360 4 := block (n:=12) z_1_1_2_2_14_63 (by decide)
private lemma b_1_1_2_2_15 : barrier 66991573415 66163751360 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 66991573415 66163751360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 66991573415 66163751360 [] := by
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

private lemma row_1_1_2_2 : certified 1098222515 1067157280 [61] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 36793685157403 (by decide)) (takeCase (fun _ => quick 1232033185103767 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 45027123115 43754067840 [61] := branch (takeCase (fun _ => quick 154978760507 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 801779363147939 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 1846112047715 1793917400800 [61] := branch (takeCase (fun _ => quick 1335972300547 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 75690593956315 73550614052160 [61] := branch (takeCase (fun _ => quick 630105770101259 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [41, 61] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_63 : safe 37580638745 37097625600 1 63 47 :=
  scan_sound 37580638745 37097625600 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(531022647331,0),(3,0),(289818006623,0),(5,0),(3,0),(111218433941,0),(7,0),(3,0),(5,0),(274760085997,0),(3,0),(686424127049,0),(65,0),(3,0),(709092130727,0),(118038996961,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(526617271987,0),(3,0),(18469918319,0),(7,0),(3,0),(115,0),(851596387591,0),(3,0),(11,0),(5,0),(3,0),(850711149401,0),(95,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 37580638745 37097625600 1 := block (n:=47) z_1_1_3_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_63 : safe 37580638745 37097625600 2 63 47 :=
  scan_sound 37580638745 37097625600 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(6668234428909,0),(3,0),(95,0),(5,0),(3,0),(31649108996509,0),(7,0),(3,0),(5,0),(23355826138381,0),(3,0),(57875125339669,0),(56131863126301,0),(3,0),(65,0),(37448311104709,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(70126370609101,0),(3,0),(65220145575589,0),(7,0),(3,0),(15100722453181,0),(65,0),(3,0),(11,0),(5,0),(3,0),(162165008061109,0),(165791500283389,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 37580638745 37097625600 2 := block (n:=47) z_1_1_3_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_63 : safe 37580638745 37097625600 3 63 47 :=
  scan_sound 37580638745 37097625600 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(2146852529874691,0),(3,0),(65,0),(5,0),(3,0),(1249842653205221,0),(7,0),(3,0),(5,0),(1723067823828013,0),(3,0),(5033176966052849,0),(65,0),(3,0),(1998557567893343,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(13449573313466803,0),(3,0),(11223786056143799,0),(7,0),(3,0),(115,0),(13862804821177471,0),(3,0),(11,0),(5,0),(3,0),(21457952008055201,0),(1235,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 37580638745 37097625600 3 := block (n:=47) z_1_1_3_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_63 : safe 37580638745 37097625600 4 63 18 :=
  scan_sound 37580638745 37097625600 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(81348872537124109,0),(3,0),(294174205698710269,0),(5,0),(3,0),(212231656836384109,0),(7,0),(3,0),(5,0),(525293765899480909,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 37580638745 37097625600 4 := block (n:=18) z_1_1_3_1_14_63 (by decide)
private lemma b_1_1_3_1_15 : barrier 37580638745 37097625600 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 37580638745 37097625600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 37580638745 37097625600 [] := by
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

private lemma row_1_1_3_1 : certified 616076045 598348800 [61] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1302913489189 (by decide)) (takeCase (fun _ => quick 92427352241929 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 25259117845 24546547200 [61] := branch (takeCase (fun _ => quick 26668475909 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 488771116245149 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1035623831645 1006422681600 [61] := branch (takeCase (fun _ => quick 11049275569789 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 42460577097445 41263344192000 [61] := branch (takeCase (fun _ => quick 167414458108469 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [41, 61] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 14169749035 13762069440 [61] := branch (takeCase (fun _ => quick 25489716155 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 543323579139875 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 580959710435 564572515360 [61] := branch (takeCase (fun _ => quick 2990954756355 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 23819348127835 23147800798080 [61] := branch (takeCase (fun _ => quick 234526656366731 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 976593273241235 949060160389600 [61] := branch (takeCase (fun _ => quick 7307786356940243 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [41, 61] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 325904227805 316527644160 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 13362073340005 12985169783040 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 547845006940205 532399497477120 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [41, 61] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7495797239515 7280135862720 [61] := branch (takeCase (fun _ => quick 20702844401675 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 307327686820115 298658906939680 [61] := branch (takeCase (fun _ => quick 1495892204104275 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [41, 61] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 172403336508845 167443124889600 [61] := branch (takeCase (fun _ => quick 491591814145069 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [41, 61] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [41, 61] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [41, 61] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 41, 61] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_63 : safe 1349777195 1333414656 1 63 48 :=
  scan_sound 1349777195 1333414656 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(63324063317,0),(5,0),(3,0),(14378143271,0),(7,0),(3,0),(5,0),(49180766191,0),(3,0),(89664643811,0),(13,0),(3,0),(2313942125,0),(10492169323,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(79940575493,0),(7,0),(3,0),(23,0),(15249683341,0),(3,0),(11,0),(5,0),(3,0),(19595669651,0),(19,0),(3,0),(5,0),(165306748699,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_159 : safe 1349777195 1333414656 1 159 3 :=
  scan_sound 1349777195 1333414656 1 159 [(3,0),(7,0),(41,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1349777195 1333414656 1 := block (n:=51) (join z_1_2_1_1_11_63 z_1_2_1_1_11_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_63 : safe 1349777195 1333414656 2 63 48 :=
  scan_sound 1349777195 1333414656 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(19,0),(5,0),(3,0),(3414976557439,0),(7,0),(3,0),(5,0),(1404606397519,0),(3,0),(5502358607527,0),(10733289120511,0),(3,0),(13,0),(2028990639415,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(18440747588311,0),(7,0),(3,0),(20213763868639,0),(13,0),(3,0),(11,0),(5,0),(3,0),(26542940471431,0),(24292653339295,0),(3,0),(5,0),(14739454963735,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_159 : safe 1349777195 1333414656 2 159 3 :=
  scan_sound 1349777195 1333414656 2 159 [(3,0),(7,0),(19,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1349777195 1333414656 2 := block (n:=51) (join z_1_2_1_1_12_63 z_1_2_1_1_12_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_63 : safe 1349777195 1333414656 3 63 48 :=
  scan_sound 1349777195 1333414656 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(50114727964823,0),(7,0),(3,0),(5,0),(208954151184559,0),(3,0),(243080297224475,0),(65,0),(3,0),(153933666105173,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(379842267373853,0),(7,0),(3,0),(115,0),(164988167372725,0),(3,0),(11,0),(5,0),(3,0),(879170254350251,0),(247,0),(3,0),(5,0),(306589865412163,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_159 : safe 1349777195 1333414656 3 159 3 :=
  scan_sound 1349777195 1333414656 3 159 [(3,0),(7,0),(205,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1349777195 1333414656 3 := block (n:=51) (join z_1_2_1_1_13_63 z_1_2_1_1_13_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_63 : safe 1349777195 1333414656 4 63 48 :=
  scan_sound 1349777195 1333414656 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(53689687427768479,0),(5,0),(3,0),(45983762863927663,0),(7,0),(3,0),(5,0),(40062518740071439,0),(3,0),(7429291477322623,0),(54807139844023663,0),(3,0),(28146039048403519,0),(72086482565619871,0),(3,0),(216117568715303503,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(305,0),(7,0),(3,0),(291250959414020143,0),(41,0),(3,0),(11,0),(5,0),(3,0),(248699839153342015,0),(6077527767589039,0),(3,0),(5,0),(324874652598362719,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_159 : safe 1349777195 1333414656 4 159 3 :=
  scan_sound 1349777195 1333414656 4 159 [(3,0),(7,0),(286985936947288927,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1349777195 1333414656 4 := block (n:=51) (join z_1_2_1_1_14_63 z_1_2_1_1_14_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_63 : safe 1349777195 1333414656 5 63 9 :=
  scan_sound 1349777195 1333414656 5 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1349777195 1333414656 5 := block (n:=9) z_1_2_1_1_15_63 (by decide)
private lemma b_1_2_1_1_16 : barrier 1349777195 1333414656 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1349777195 1333414656 [] := by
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

private lemma row_1_2_1_1 : certified 22127495 21506688 [61] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 4714139225431 (by decide)) (takeCase (fun _ => quick 55254894704419 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 907227295 882286272 [61] := branch (takeCase (fun _ => quick 40527184247 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 101999955474047 (by decide)) (takeCase (fun _ => quick 2464697229162731 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 37196319095 36174249216 [61] := branch (takeCase (fun _ => quick 1725563642911 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 6716379482332519 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1525049082895 1483144729920 [61] := branch (takeCase (fun _ => quick 11424997944455 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 62527012398695 60808934438784 [61] := branch (takeCase (fun _ => quick 2562163103954863 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [41, 61] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_2_1 : certified 508932385 495549936 [61] := branch (takeCase (fun _ => quick 3438327401 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 7802261670017 (by decide)) (takeCase (fun _ => quick 473515882062533 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 20866227785 20329346184 [61] := branch (takeCase (fun _ => quick 601202049457 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 3493665109859929 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 855515339185 833514992352 [61] := branch (takeCase (fun _ => quick 49351691641145 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 35076128906585 34174126485240 [61] := branch (takeCase (fun _ => quick 209227864926145 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [41, 61] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 11705444855 11398544640 [61] := branch (takeCase (fun _ => quick 119613300127 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 374548915907815 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 479923239055 467611724160 [61] := branch (takeCase (fun _ => quick 3969520908935 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 19676852801255 19172352084480 [61] := branch (takeCase (fun _ => quick 191158799199535 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 806750964851455 786066706857600 [61] := branch (takeCase (fun _ => quick 3964793247604631 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [41, 61] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 269225231665 262167422832 [61] := branch (takeCase (fun _ => quick 293242300025 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 195742830073265 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 11038234498265 10755106417608 [61] := branch (takeCase (fun _ => quick 556252431998113 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 452567614428865 440965605203424 [61] := branch (takeCase (fun _ => quick 2890224300083753 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [41, 61] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6192180328295 6029851621248 [61] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 253879393460095 247367484366912 [61] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [41, 61] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 142420147550785 138686588184816 [61] := branch (takeCase (fun _ => quick 5465023170883625 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [41, 61] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [41, 61] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 41, 61] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_63 : safe 25645766705 25338378240 1 63 48 :=
  scan_sound 25645766705 25338378240 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(32545291511,0),(5,0),(3,0),(163932879389,0),(7,0),(3,0),(5,0),(353328644149,0),(3,0),(35475591665,0),(65,0),(3,0),(277018905983,0),(417922242889,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(384227062123,0),(3,0),(100929418631,0),(7,0),(3,0),(115,0),(705429094879,0),(3,0),(11,0),(5,0),(3,0),(399939503489,0),(95,0),(3,0),(5,0),(295572573145,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_159 : safe 25645766705 25338378240 1 159 4 :=
  scan_sound 25645766705 25338378240 1 159 [(3,0),(7,0),(205,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 25645766705 25338378240 1 := block (n:=52) (join z_1_3_1_1_11_63 z_1_3_1_1_11_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_63 : safe 25645766705 25338378240 2 63 48 :=
  scan_sound 25645766705 25338378240 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(15583691876197,0),(7,0),(3,0),(5,0),(25826741366869,0),(3,0),(9507210409117,0),(12207504253669,0),(3,0),(65,0),(45164820871885,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(58064223271189,0),(3,0),(28482422869933,0),(7,0),(3,0),(68059534128517,0),(65,0),(3,0),(11,0),(5,0),(3,0),(62139597986365,0),(9522992235205,0),(3,0),(5,0),(81777834823021,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_159 : safe 25645766705 25338378240 2 159 4 :=
  scan_sound 25645766705 25338378240 2 159 [(3,0),(7,0),(95,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 25645766705 25338378240 2 := block (n:=52) (join z_1_3_1_1_12_63 z_1_3_1_1_12_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_63 : safe 25645766705 25338378240 3 63 48 :=
  scan_sound 25645766705 25338378240 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(3361218898933229,0),(7,0),(3,0),(5,0),(620097320658037,0),(3,0),(2429469197038553,0),(65,0),(3,0),(5953938347687927,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9418666949565547,0),(3,0),(3104949179525135,0),(7,0),(3,0),(115,0),(7161482382281239,0),(3,0),(11,0),(5,0),(3,0),(1157697371828489,0),(1235,0),(3,0),(5,0),(9725411943714577,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_159 : safe 25645766705 25338378240 3 159 4 :=
  scan_sound 25645766705 25338378240 3 159 [(3,0),(7,0),(205,0),(3,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 25645766705 25338378240 3 := block (n:=52) (join z_1_3_1_1_13_63 z_1_3_1_1_13_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_63 : safe 25645766705 25338378240 4 63 22 :=
  scan_sound 25645766705 25338378240 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(38174926629879733,0),(7,0),(3,0),(5,0),(211315068865510549,0),(3,0),(61009395200291941,0),(133644486158415541,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 25645766705 25338378240 4 := block (n:=22) z_1_3_1_1_14_63 (by decide)
private lemma b_1_3_1_1_15 : barrier 25645766705 25338378240 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 25645766705 25338378240 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 25645766705 25338378240 [] := by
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

private lemma row_1_3_1_1 : certified 420422405 408683520 [61] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5115785250349 (by decide)) (takeCase (fun _ => quick 419945694291121 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 17237318605 16765754880 [61] := branch (takeCase (fun _ => quick 184056563213 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 524873035943525 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 706730062805 687405680640 [61] := branch (takeCase (fun _ => quick 1501439958853 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 28975932575005 28183642636800 [61] := branch (takeCase (fun _ => quick 193182137276861 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 1188013235575205 1155529357839360 [61] := branch (takeCase (fun _ => quick 14029057995026293 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [41, 61] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 9669715315 9416749440 [61] := branch (takeCase (fun _ => quick 22399591859 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 211222720924763 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 396458327915 386310935360 [61] := branch (takeCase (fun _ => quick 2906108979451 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 16254791444515 15838972558080 [61] := branch (takeCase (fun _ => quick 161307739153667 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 666446449225115 649398099089600 [61] := branch (takeCase (fun _ => quick 5069487061327947 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [41, 61] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 222403452245 216602265600 [61] := branch (takeCase (fun _ => quick 673349795269 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 7985541487085149 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 9118541542045 8885850086400 [61] := branch (takeCase (fun _ => quick 75769757406269 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 373860203223845 364325010739200 [61] := branch (takeCase (fun _ => quick 3721210727278069 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [41, 61] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5115279401635 4981869137280 [61] := branch (takeCase (fun _ => quick 7887772116611 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 209726455467035 204375250560320 [61] := branch (takeCase (fun _ => quick 1776964150903499 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [41, 61] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 117651426237605 114583007185920 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [41, 61] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [41, 61] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 41, 61] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 7988025695 7765043328 [61] := branch (takeCase (fun _ => quick 3981960247 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 560836605616831 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 327509053495 318551658432 [61] := branch (takeCase (fun _ => quick 18387358976351 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 54673683042834599 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 13427871193295 13060802877696 [61] := branch (takeCase (fun _ => quick 653457952701511 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 550542718925095 535493102867520 [61] := branch (takeCase (fun _ => quick 558559046234351 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [41, 61] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 183724590985 178919540016 [61] := branch (takeCase (fun _ => quick 5520077968961 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 28710894446876249 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 7532708230385 7339961129704 [61] := branch (takeCase (fun _ => quick 444177192020601 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 308841037445785 300942666306912 [61] := branch (takeCase (fun _ => quick 7562790892781393 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [41, 61] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4225665592655 4115472963840 [61] := branch (takeCase (fun _ => quick 29978065538503 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 173252289298855 168832378968960 [61] := branch (takeCase (fun _ => quick 2065032335514479 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [41, 61] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 97190308631065 94656201711792 [61] := branch (takeCase (fun _ => quick 3539891201327249 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [41, 61] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [41, 61] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 41, 61] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 151772488205 147535879680 [61] := branch (takeCase (fun _ => quick 293632270285 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5655939194221093 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6222672016405 6052483825920 [61] := branch (takeCase (fun _ => quick 22957027560197 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 255129552672605 248155349621760 [61] := branch (takeCase (fun _ => quick 2210321146902397 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [41, 61] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3490767228715 3399472560960 [61] := branch (takeCase (fun _ => quick 24183313204283 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 143121456377315 139459314822240 [61] := branch (takeCase (fun _ => quick 776659020787459 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [41, 61] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 80287646260445 78194016230400 [61] := branch (takeCase (fun _ => quick 55447606508029 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [41, 61] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [41, 61] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 41, 61] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2883677275895 2803181770368 [61] := branch (takeCase (fun _ => quick 59327981585311 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 118230768311695 114997195008192 [61] := branch (takeCase (fun _ => quick 6663473843049095 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [41, 61] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 66324577345585 64589979958896 [61] := branch (takeCase (fun _ => quick 1544715396478841 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [41, 61] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [41, 61] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 41, 61] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 54789868242005 53260453693440 [61] := branch (takeCase (fun _ => quick 16801001789125 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [41, 61] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2_1 : certified 1260166969566115 1227209620519680 [61] := branch (takeCase (fun _ => quick 9684638795755907 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [41, 61] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [41, 61] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 41, 61] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1041007496598095 1011948620231808 [61] := branch (takeCase (fun _ => quick 54569724651386311 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [41, 61] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [41, 61] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 41, 61] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [41, 61] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 41, 61] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [41, 61] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 41, 61] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 41, 61] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

private lemma row_2_1_1_1 : certified 15139865 14757120 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2 : certified 620734465 605393280 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 25450113065 24821475840 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1043454635665 1017680860800 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 42781640062265 41724915644160 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [41, 61] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_2_1_2_1 : certified 348216895 340028640 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 14276892695 13949270160 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 585352600495 571928172480 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 23999456620295 23449063167600 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 983977721432095 961411597967520 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [41, 61] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8008988585 7821273600 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 328368531985 320858438400 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 13463109811385 13155382195200 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 551987502266785 539370856224000 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [41, 61] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 184206737455 179889907680 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 7552476235655 7379769307920 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 309651525661855 302574824717760 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [41, 61] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4236754961465 4137468491520 [61] := branch (takeCase (fun _ => quick 51545 (by decide)) (takeCase (fun _ => quick 51545 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 173706953420065 169734719306880 [61] := branch (takeCase (fun _ => quick 51545 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [41, 61] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 97445364113695 95161775919840 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [41, 61] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [41, 61] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 41, 61] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

private lemma row_2_2_1_1 : certified 287657435 281123136 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 11793954835 11532741984 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 483552148235 472849114752 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 19825638077635 19386820398240 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 812851161183035 794859643021248 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [41, 61] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6616121005 6477545592 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 271260961205 265733596548 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 11121699409405 10895231685744 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 455989675785605 446704653342780 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [41, 61] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 152170783115 148995262080 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6239002107715 6112353251520 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 255799086416315 250610030818560 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [41, 61] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3499928011645 3426902741304 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 143497048477445 140584605315876 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [41, 61] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 80498344267835 78818774763456 [61] := branch (takeCase (fun _ => quick 10309 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [41, 61] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [41, 61] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 41, 61] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5465491265 5342077440 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 224085141865 219152367360 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 9187490816465 8985374254080 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 376687123475065 368400471609600 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [41, 61] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 125706299095 123090367680 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5153958262895 5049635797920 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 211312288778695 207037998437760 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [41, 61] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2891244879185 2831301043200 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 118541040046585 116150754700800 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [41, 61] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 66498632221255 65120146580160 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [41, 61] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [41, 61] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 41, 61] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 103844334035 101500209216 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4257617695435 4163925249504 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 174562325512835 170723351901312 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [41, 61] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2388419682805 2338733987352 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 97925206995005 95943777623988 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [41, 61] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 54933652704515 53795110884480 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [41, 61] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4_1 : certified 1263474012203845 1237291779518424 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [41, 61] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [41, 61] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 41, 61] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1973042346665 1928504712960 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 80894736213265 79114610010240 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [41, 61] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 45379973973295 44435962761120 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [41, 61] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 1043739401385785 1022107497868800 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [41, 61] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [41, 61] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 41, 61] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 37487804586635 36641590284096 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [41, 61] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 862219505492605 844283309462712 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [41, 61] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [41, 61] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 41, 61] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 712268287146065 696190216135680 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [41, 61] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [41, 61] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 41, 61] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [41, 61] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 41, 61] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [41, 61] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 41, 61] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 41, 61] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_63 : safe 12005912945 11899238400 1 63 48 :=
  scan_sound 12005912945 11899238400 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(44933261227,0),(3,0),(101113600199,0),(7,0),(3,0),(115,0),(124537132831,0),(3,0),(11,0),(5,0),(3,0),(101165131841,0),(95,0),(3,0),(5,0),(374376607897,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_159 : safe 12005912945 11899238400 1 159 33 :=
  scan_sound 12005912945 11899238400 1 159 [(3,0),(7,0),(205,0),(3,0),(120016326947,0),(13,0),(3,0),(358845988553,0),(5,0),(3,0),(156802083671,0),(65,0),(3,0),(5,0),(11,0),(3,0),(309777080939,0),(208808238613,0),(3,0),(57670265297,0),(460827637891,0),(3,0),(7,0),(5,0),(3,0),(11,0),(418152238519,0),(3,0),(5,0),(7,0),(3,0),(13,0),(138285720523,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 12005912945 11899238400 1 := block (n:=81) (join z_3_1_1_1_11_63 z_3_1_1_1_11_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_63 : safe 12005912945 11899238400 2 63 48 :=
  scan_sound 12005912945 11899238400 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(17874452781781,0),(3,0),(6971890717549,0),(7,0),(3,0),(41144255832901,0),(65,0),(3,0),(11,0),(5,0),(3,0),(29395886674429,0),(7428313706629,0),(3,0),(5,0),(34985811978541,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_159 : safe 12005912945 11899238400 2 159 33 :=
  scan_sound 12005912945 11899238400 2 159 [(3,0),(7,0),(95,0),(3,0),(27131680491301,0),(13,0),(3,0),(13444925879821,0),(5,0),(3,0),(74601495880909,0),(31355618917309,0),(3,0),(5,0),(11,0),(3,0),(845,0),(64057271686741,0),(3,0),(95,0),(20745187685989,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(10835917194901,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 12005912945 11899238400 2 := block (n:=81) (join z_3_1_1_1_12_63 z_3_1_1_1_12_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_63 : safe 12005912945 11899238400 3 63 48 :=
  scan_sound 12005912945 11899238400 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2738304717886123,0),(3,0),(2692879664800079,0),(7,0),(3,0),(115,0),(4849877566445911,0),(3,0),(11,0),(5,0),(3,0),(1566458196957641,0),(1235,0),(3,0),(5,0),(1468986156264913,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_159 : safe 12005912945 11899238400 3 159 33 :=
  scan_sound 12005912945 11899238400 3 159 [(3,0),(7,0),(205,0),(3,0),(667532761378643,0),(13,0),(3,0),(205,0),(5,0),(3,0),(9773489917564031,0),(65,0),(3,0),(5,0),(11,0),(3,0),(334684858438379,0),(8995502785023637,0),(3,0),(7687910151325433,0),(17663887359634291,0),(3,0),(7,0),(5,0),(3,0),(11,0),(5466366595832479,0),(3,0),(5,0),(7,0),(3,0),(13,0),(14321660404534027,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 12005912945 11899238400 3 := block (n:=81) (join z_3_1_1_1_13_63 z_3_1_1_1_13_159) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_63 : safe 12005912945 11899238400 4 63 30 :=
  scan_sound 12005912945 11899238400 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(168463336622664469,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 12005912945 11899238400 4 := block (n:=30) z_3_1_1_1_14_63 (by decide)
private lemma b_3_1_1_1_15 : barrier 12005912945 11899238400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 12005912945 11899238400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 12005912945 11899238400 [] := by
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

private lemma row_3_1_1_1 : certified 196818245 191923200 [61] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3877947949549 (by decide)) (takeCase (fun _ => quick 293827702290289 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 8069548045 7873420800 [61] := branch (takeCase (fun _ => quick 90511347149 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65288352566309 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 330851469845 322814822400 [61] := branch (takeCase (fun _ => quick 477218004229 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 6753123668958109 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 13564910263645 13235412288000 [61] := branch (takeCase (fun _ => quick 10886263605629 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 556161320809445 542651908377600 [61] := branch (takeCase (fun _ => quick 4579854351708469 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [41, 61] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4526819635 4422230400 [61] := branch (takeCase (fun _ => quick 26615771123 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 188797877227163 (by decide)) (takeCase (fun _ => quick 3131392460418743 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 185599605035 181416737600 [61] := branch (takeCase (fun _ => quick 980239455163 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 6623340143346723 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 7609583806435 7438191532800 [61] := branch (takeCase (fun _ => quick 42602362921283 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 311992936063835 304965958136000 [61] := branch (takeCase (fun _ => quick 849908649222923 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [41, 61] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 104116851605 101719296000 [61] := branch (takeCase (fun _ => quick 805791468421 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3364846819907101 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4268790915805 4172913024000 [61] := branch (takeCase (fun _ => quick 47711731856381 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 175020427548005 171091855872000 [61] := branch (takeCase (fun _ => quick 968234471765941 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [41, 61] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2394687586915 2339551804800 [61] := branch (takeCase (fun _ => quick 5127718748867 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 98182191063515 95977327611200 [61] := branch (takeCase (fun _ => quick 1032185873867147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [41, 61] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 55077814499045 53809699507200 [61] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [41, 61] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6_1 : certified 1266789733478035 1237623096662400 [61] := branch (takeCase (fun _ => quick 10829759682876563 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [41, 61] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [41, 61] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 41, 61] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3739546655 3656136960 [61] := branch (takeCase (fun _ => quick 8786985847 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 119667758991871 (by decide)) (takeCase (fun _ => quick 10229036874959851 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 153321412855 149988666240 [61] := branch (takeCase (fun _ => quick 1262911535519 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 4743638122831847 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 6286177927055 6149622366720 [61] := branch (takeCase (fun _ => quick 57593193723271 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 257733295009255 252134604086400 [61] := branch (takeCase (fun _ => quick 1517379073473071 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [41, 61] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 86009573065 84243489120 [61] := branch (takeCase (fun _ => quick 754669591457 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 183420298304729 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3526392495665 3455988851280 [61] := branch (takeCase (fun _ => quick 15449289412825 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 144582092322265 141697548699840 [61] := branch (takeCase (fun _ => quick 1400794490650385 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [41, 61] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1978220180495 1937752588800 [61] := branch (takeCase (fun _ => quick 15125133142279 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 81107027400295 79493993107200 [61] := branch (takeCase (fun _ => quick 964270959933359 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [41, 61] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 45499064151385 44568461881440 [61] := branch (takeCase (fun _ => quick 73483075307729 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [41, 61] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 1046478475481855 1025074775612160 [61] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [41, 61] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [41, 61] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 41, 61] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 71051386445 69476198400 [61] := branch (takeCase (fun _ => quick 289338404749 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 519234451511269 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 2913106844245 2850178329600 [61] := branch (takeCase (fun _ => quick 34493266686149 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 119437380614045 116858965708800 [61] := branch (takeCase (fun _ => quick 819254906957629 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [41, 61] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1634181888235 1600847404800 [61] := branch (takeCase (fun _ => quick 16854063528443 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 67001457417635 65672859011200 [61] := branch (takeCase (fun _ => quick 510760483655043 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [41, 61] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 37586183429405 36822385152000 [61] := branch (takeCase (fun _ => quick 61286276438461 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [41, 61] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 864482218876315 846917753337600 [61] := branch (takeCase (fun _ => quick 8296197111387467 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [41, 61] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [41, 61] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 41, 61] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1349976342455 1320057365760 [61] := branch (takeCase (fun _ => quick 3783115913695 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 55349030040655 54153781933440 [61] := branch (takeCase (fun _ => quick 412408893004487 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [41, 61] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 31049455876465 30416321802720 [61] := branch (takeCase (fun _ => quick 281427575721785 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 1273027690935065 1247793392049680 [61] := branch (takeCase (fun _ => quick 6163678717203025 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [41, 61] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 714137485158695 699630403852800 [61] := branch (takeCase (fun _ => quick 1391626099650799 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [41, 61] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [41, 61] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 41, 61] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 25649550506645 25081099545600 [61] := branch (takeCase (fun _ => quick 12916103003269 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 1051631570772445 1028922250406400 [61] := branch (takeCase (fun _ => quick 2601600829321469 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [41, 61] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 589939661652835 577910335363200 [61] := branch (takeCase (fun _ => quick 1409664996413123 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [41, 61] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [41, 61] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 41, 61] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 487341459626255 476540900962560 [61] := branch (takeCase (fun _ => quick 1716727640329735 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [41, 61] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [41, 61] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 41, 61] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [41, 61] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 41, 61] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [41, 61] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 41, 61] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [41, 61] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 41, 61] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 41, 61] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2558637185 2495082240 [61] := branch (takeCase (fun _ => quick 20721321193 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 18057692091745 (by decide)) (takeCase (fun _ => quick 620837018732533 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 104904124585 102357778560 [61] := branch (takeCase (fun _ => quick 1151106342593 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3194889156717689 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4301069107985 4196728327680 [61] := branch (takeCase (fun _ => quick 46573764822745 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 176343833427385 172065920841600 [61] := branch (takeCase (fun _ => quick 255683514613553 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [41, 61] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 58848655255 57490853280 [61] := branch (takeCase (fun _ => quick 202172702399 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 833990182691399 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2412794865455 2358493814320 [61] := branch (takeCase (fun _ => quick 22627281332359 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 98924589483655 96699615216960 [61] := branch (takeCase (fun _ => quick 857564509184015 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [41, 61] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1353519070865 1322393587200 [61] := branch (takeCase (fun _ => quick 1687063793497 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 55494281905465 54249622636800 [61] := branch (takeCase (fun _ => quick 143697017665457 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [41, 61] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 31130938629895 30415156467360 [61] := branch (takeCase (fun _ => quick 263450892421583 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 1276368483825695 1247745585553840 [61] := branch (takeCase (fun _ => quick 12906987753114487 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [41, 61] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 716011588487585 699548702711040 [61] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [41, 61] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [41, 61] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 41, 61] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 48614106515 47531316672 [61] := branch (takeCase (fun _ => quick 384164511763 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 4032891708850747 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1993178367115 1949915681568 [61] := branch (takeCase (fun _ => quick 1647130112027 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 81720313051715 79947674642304 [61] := branch (takeCase (fun _ => quick 1458185867433187 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [41, 61] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1118124449845 1095200754984 [61] := branch (takeCase (fun _ => quick 33975934202933 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 45843102443645 44929307162796 [61] := branch (takeCase (fun _ => quick 447951703602709 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [41, 61] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 25716862346435 25191597836160 [61] := branch (takeCase (fun _ => quick 177658411727203 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 1054391356203835 1033455311231040 [61] := branch (takeCase (fun _ => quick 4693416984832811 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [41, 61] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 591487833968005 579408730703208 [61] := branch (takeCase (fun _ => quick 31684367867050805 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [41, 61] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [41, 61] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 41, 61] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 923668023785 903219770880 [61] := branch (takeCase (fun _ => quick 5529400166785 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 37870388975185 37053515838720 [61] := branch (takeCase (fun _ => quick 264939597983129 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [41, 61] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 21244364547055 20811688887360 [61] := branch (takeCase (fun _ => quick 245117033237159 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 871018946429255 853774760783840 [61] := branch (takeCase (fun _ => quick 319492900397903 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [41, 61] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 488620384582265 478706478566400 [61] := branch (takeCase (fun _ => quick 5558454972959857 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [41, 61] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [41, 61] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 41, 61] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 17549692451915 17161300400832 [61] := branch (takeCase (fun _ => quick 791258460221083 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 719537390528515 704021918824608 [61] := branch (takeCase (fun _ => quick 39911289893726627 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [41, 61] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 403642926394045 395424963402504 [61] := branch (takeCase (fun _ => quick 1771113706588013 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [41, 61] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [41, 61] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 41, 61] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 333444156586385 326064832369920 [61] := branch (takeCase (fun _ => quick 3908838648367705 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [41, 61] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [41, 61] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 41, 61] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [41, 61] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [41, 61] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 41, 61] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [41, 61] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [41, 61] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 41, 61] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [41, 61] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 41, 61] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 41, 61] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 33262283405 32436149760 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1363753619605 1330654429440 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 55913898403805 54557603896320 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [41, 61] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 765032518315 747382950720 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 31366333250915 30660495811680 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 1286019663287515 1257098123111040 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [41, 61] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 17595747921245 17191159372800 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 721425664771045 705246847603200 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [41, 61] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 404702202188635 395398017080640 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [41, 61] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [41, 61] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 41, 61] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 631983384695 617908652928 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 25911318772495 25348966880832 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 1062364069672295 1039322354224896 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [41, 61] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 14535617847985 14237645211216 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 595960331767385 584082445212504 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [41, 61] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 334319210503655 327491586051840 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [41, 61] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [41, 61] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 41, 61] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 12007684309205 11741886213120 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 492315056677405 481696903457280 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [41, 61] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 276176739111715 270552628160640 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [41, 61] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [41, 61] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [41, 61] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 41, 61] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 228146001874895 223097459856768 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [41, 61] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [41, 61] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [41, 61] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 41, 61] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [41, 61] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [41, 61] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 41, 61] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [41, 61] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 41, 61] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [41, 61] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 41, 61] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 41, 61] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 432409684265 421670027520 [61] := branch (takeCase (fun _ => quick 18203643457 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 17728797054865 17298510890880 [61] := branch (takeCase (fun _ => quick 147858720807257 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 726880679249465 709248986288640 [61] := branch (takeCase (fun _ => quick 4338512203173553 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [41, 61] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 9945422738095 9715980217440 [61] := branch (takeCase (fun _ => quick 654380005415 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 407762332261895 398586521777360 [61] := branch (takeCase (fun _ => quick 2944944234282831 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [41, 61] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 228744722976185 223485114585600 [61] := branch (takeCase (fun _ => quick 1144632490854193 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [41, 61] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [41, 61] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [41, 61] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 41, 61] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 8215784001035 8032814024256 [61] := branch (takeCase (fun _ => quick 98933623806427 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 336847144042435 329536632471264 [61] := branch (takeCase (fun _ => quick 11545706712565859 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [41, 61] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 188963032023805 185089423142232 [61] := branch (takeCase (fun _ => quick 504140404124093 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [41, 61] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [41, 61] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [41, 61] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 41, 61] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 156099896019665 152644549962240 [61] := branch (takeCase (fun _ => quick 1745128532176153 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [41, 61] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [41, 61] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 41, 61] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [41, 61] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 41, 61] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [41, 61] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 41, 61] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [41, 61] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 41, 61] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 41, 61] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5621325895445 5481710438400 [61] := branch (takeCase (fun _ => quick 3981372084229 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 230474361713245 224880644889600 [61] := branch (takeCase (fun _ => quick 2271673345557629 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [41, 61] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 129290495595235 126307744684800 [61] := branch (takeCase (fun _ => quick 300141831732803 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [41, 61] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [41, 61] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 41, 61] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 106805192013455 104426583851520 [61] := branch (takeCase (fun _ => quick 425757612342919 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [41, 61] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [41, 61] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 41, 61] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [41, 61] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 41, 61] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [41, 61] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 41, 61] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [41, 61] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 41, 61] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 41, 61] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 73077236640785 71262235779840 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [41, 61] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [41, 61] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 41, 61] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [41, 61] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 41, 61] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [41, 61] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 41, 61] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [41, 61] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 41, 61] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 41, 61] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 950004076330205 926409065218560 [61] := branch (takeCase (fun _ => quick 8818608357420541 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [41, 61] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [41, 61] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 41, 61] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [41, 61] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 41, 61] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [41, 61] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 41, 61] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 41, 61] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [41, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [41, 61] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 41, 61] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [41, 61] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 41, 61] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 41, 61] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [41, 61] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 41, 61] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [41, 61] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 41, 61] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 41, 61] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [41, 61] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 41, 61] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 41, 61] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 41, 61] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 41, 61] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 41, 61] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 41, 61] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 41, 57, 61, 65, 69, 95, 115, 123, 183, 195, 205, 247, 285, 299, 305, 345, 437, 533, 615, 741, 779, 793, 897, 915, 943, 1159, 1235, 1311, 1403, 1495, 1599, 2185, 2337, 2379, 2501, 2665, 2829, 3477, 3705, 3895, 3965, 4209, 4485, 4715, 5681, 5795, 6555, 7015, 7503, 7995, 10127, 11685, 11895, 12259, 12505, 14145, 15067, 17043, 17385, 17917, 18239, 21045, 26657, 28405, 30381, 32513, 36777, 37515, 45201, 47519, 50635, 53751, 54717, 57523, 61295, 75335, 79971, 85215, 89585, 91195, 97539, 133285, 142557, 151905, 162565, 172569, 183885, 226005, 232921, 237595, 268755, 273585, 287615, 346541, 399855, 487695, 617747, 698763, 712785, 747799, 862845, 1039623, 1092937, 1164605, 1732705, 1853241, 2243397, 3088735, 3278811, 3493815, 3738995, 5198115, 5464685, 9266205, 11216985, 14208181, 16394055, 42624543, 71040905]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 213122715 39 31 206850405 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*41^g*61^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*41^g*61^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 41 g*geomSum 61 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 213122715 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 41)) (Nat.le_self_pow hh.ne' 61))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 63^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 63^8 ≤ m := by
      rw [show 63^8=63^7*63 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 213122715*63^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 63 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 63) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=61) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*41^g*61^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*41^g) (61^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (41^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 41),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 213122715 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*41^(g-1)*61^(h-1)*m
  have en : 3*N*m = 213122715*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 61) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (42624543*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 213122715*M = 42624543*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (42624543*M) := (show Odd 42624543 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 61 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (41, 1, false), (61, 1, false)] 63 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*41^e5*61^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := caseK
