import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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

private def limit (N D : ℕ) := max 99 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*99*(3000000*99) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*99+1) ≤ N*u*(3000000*99) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*99+1) ≤ N*u^2*(3000000*99))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 99 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*99^3*(3000000*99)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*99 ≤ q := by omega
  have pp : 99 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*99 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 99^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<99) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 99^3 ≤ p^a*q^(b-1) := by
      have l : 99^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 99^3=99*99^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 99 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*99+1) ≤ N*p^a*(3000000*99) := by
    have t : D*(u+1)*(3000000*99+1) ≤ N*u*(3000000*99) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*99+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*99 ≤ q-3000000*99 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    99 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 99 n)
    (cap : 10^21 ≤ 3*(N*(99+2*n)^a)*(99+2*n) ∨
      D*(99+2*n)^2 ≤ N*(98+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 99+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (98+2*n) (by omega)
      rw [show 98+2*n+1 = 99+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (98+2*n)^2*x) eq
      have pos : 0 < (98+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-49) (by omega)
  rw [show 99+2*(k-49)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*99^2≤N*98^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*99^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*99^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*99^2) :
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
private lemma z_1_1_1_1_11_99 : safe 85413835 84295680 1 99 27 :=
  scan_sound 85413835 84295680 1 99 [(3,0),(1083940675,23),(65,0),(3,0),(1411706893,20),(369925067,19),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(455553809,14),(3,0),(692857765,13),(7,0),(3,0),(115,0),(794646317,12),(3,0),(11,0),(5,0),(3,0),(1198434547,10),(95,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 85413835 84295680 1 := block (n:=27) z_1_1_1_1_11_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_99 : safe 85413835 84295680 2 99 27 :=
  scan_sound 85413835 84295680 2 99 [(3,0),(11880899207,0),(3986111711,0),(3,0),(65,0),(191888202263,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(117491188847,0),(3,0),(68257634999,0),(7,0),(3,0),(129978745535,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(80610920063,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 85413835 84295680 2 := block (n:=27) z_1_1_1_1_12_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_99 : safe 85413835 84295680 3 99 27 :=
  scan_sound 85413835 84295680 3 99 [(3,0),(6295335373435,0),(65,0),(3,0),(6017688517621,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(33546293412881,0),(3,0),(23233261780669,0),(7,0),(3,0),(115,0),(18600729413717,0),(3,0),(11,0),(5,0),(3,0),(44987732846347,0),(1235,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 85413835 84295680 3 := block (n:=27) z_1_1_1_1_13_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_99 : safe 85413835 84295680 4 99 27 :=
  scan_sound 85413835 84295680 4 99 [(3,0),(155,0),(1682768424166223,0),(3,0),(1099971115207967,0),(155,0),(3,0),(2646435623094575,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4335582794806127,0),(3,0),(3856680741511103,0),(7,0),(3,0),(2743725016368911,0),(94571666839199,0),(3,0),(11,0),(5,0),(3,0),(3283889935909151,0),(711674742843023,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 85413835 84295680 4 := block (n:=27) z_1_1_1_1_14_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_99 : safe 85413835 84295680 5 99 14 :=
  scan_sound 85413835 84295680 5 99 [(3,0),(65,0),(1235,0),(3,0),(1235,0),(168770167170264347,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 85413835 84295680 5 := block (n:=14) z_1_1_1_1_15_99 (by decide)
private lemma b_1_1_1_1_16 : barrier 85413835 84295680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 85413835 84295680 [] := by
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
private lemma z_1_1_1_1_21_99 : safe 8285141995 8177541120 1 99 28 :=
  scan_sound 8285141995 8177541120 1 99 [(3,0),(8491930147,0),(65,0),(3,0),(160530710317,0),(126225447851,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(88992444593,0),(3,0),(71792755141,0),(7,0),(3,0),(115,0),(144988568141,0),(3,0),(11,0),(5,0),(3,0),(49091754451,0),(95,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 8285141995 8177541120 1 := block (n:=28) z_1_1_1_1_21_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_99 : safe 8285141995 8177541120 2 99 28 :=
  scan_sound 8285141995 8177541120 2 99 [(3,0),(6140769733607,0),(10718971199,0),(3,0),(65,0),(395150462327,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(14653566613199,0),(3,0),(14040624566807,0),(7,0),(3,0),(9764431591199,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(1555459519199,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 8285141995 8177541120 2 := block (n:=28) z_1_1_1_1_22_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_99 : safe 8285141995 8177541120 3 99 28 :=
  scan_sound 8285141995 8177541120 3 99 [(3,0),(127403332233307,0),(65,0),(3,0),(479601302582293,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(665206623723953,0),(3,0),(2057816808508381,0),(7,0),(3,0),(115,0),(1400153928817781,0),(3,0),(11,0),(5,0),(3,0),(3015873870614251,0),(1235,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 8285141995 8177541120 3 := block (n:=28) z_1_1_1_1_23_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_99 : safe 8285141995 8177541120 4 99 17 :=
  scan_sound 8285141995 8177541120 4 99 [(3,0),(155,0),(18014827603108271,0),(3,0),(176186749400374655,0),(155,0),(3,0),(57697616102929295,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(158090998866814415,0),(3,0),(153350200547734559,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 8285141995 8177541120 4 := block (n:=17) z_1_1_1_1_24_99 (by decide)
private lemma b_1_1_1_1_25 : barrier 8285141995 8177541120 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 8285141995 8177541120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 8285141995 8177541120 [] := by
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

private lemma row_1_1_1_1 : certified 880555 860160 [97] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 44271244847 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 705838613890799 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_99 : safe 2647828885 2615800320 1 99 33 :=
  scan_sound 2647828885 2615800320 1 99 [(3,0),(42263022685,0),(65,0),(3,0),(15485516371,0),(33075214037,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8235427535,0),(3,0),(27169162171,0),(7,0),(3,0),(115,0),(22022387507,0),(3,0),(11,0),(5,0),(3,0),(50073073837,0),(95,0),(3,0),(5,0),(74086114853,0),(3,0),(7,0),(51812731547,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2647828885 2615800320 1 := block (n:=33) z_1_1_1_2_11_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_99 : safe 2647828885 2615800320 2 99 33 :=
  scan_sound 2647828885 2615800320 2 99 [(3,0),(141164042393,0),(3719423324993,0),(3,0),(65,0),(626521239305,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8460728862641,0),(3,0),(4529966847593,0),(7,0),(3,0),(6572102326625,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(3226681443233,0),(3,0),(5,0),(9182327544617,0),(3,0),(7,0),(95,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2647828885 2615800320 2 := block (n:=33) z_1_1_1_2_12_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_99 : safe 2647828885 2615800320 3 99 33 :=
  scan_sound 2647828885 2615800320 3 99 [(3,0),(14545744704037,0),(65,0),(3,0),(279288413974891,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(984058565998031,0),(3,0),(613676151403939,0),(7,0),(3,0),(115,0),(1300167512054027,0),(3,0),(11,0),(5,0),(3,0),(103894992313237,0),(1235,0),(3,0),(5,0),(1989373646514941,0),(3,0),(7,0),(337746931808579,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2647828885 2615800320 3 := block (n:=33) z_1_1_1_2_13_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_99 : safe 2647828885 2615800320 4 99 33 :=
  scan_sound 2647828885 2615800320 4 99 [(3,0),(155,0),(19740805401761489,0),(3,0),(3939272387609345,0),(155,0),(3,0),(46047446298748145,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(38606398325797553,0),(3,0),(113750661401637473,0),(7,0),(3,0),(168425097388788497,0),(171172566150587777,0),(3,0),(11,0),(5,0),(3,0),(179590086455728385,0),(37343899404329873,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2647828885 2615800320 4 := block (n:=33) z_1_1_1_2_14_99 (by decide)
private lemma b_1_1_1_2_15 : barrier 2647828885 2615800320 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 2647828885 2615800320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2647828885 2615800320 [] := by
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

private lemma row_1_1_1_2 : certified 27297205 26691840 [97] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 27415005521 (by decide)) (takeCase (fun _ => quick 1479924196337 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [97] := branch (takeCase (fun _ => quick 402646677233 (by decide)) (takeCase (fun _ => quick 32690416824209 (by decide)) (takeCase (fun _ => quick 433459192511537 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [97] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [97] := branch (takeCase (fun _ => quick 181676528105777 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 97] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_99 : safe 1964518205 1942312960 1 99 39 :=
  scan_sound 1964518205 1942312960 1 99 [(3,0),(27383667125,0),(65,0),(3,0),(32317670267,0),(37341355629,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(21490038551,0),(3,0),(40986463139,0),(7,0),(3,0),(115,0),(45491300699,0),(3,0),(11,0),(5,0),(3,0),(43872115589,0),(95,0),(3,0),(5,0),(7204457277,0),(3,0),(7,0),(19269970819,0),(3,0),(14872613999,0),(13,0),(3,0),(43174886957,0),(5,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1964518205 1942312960 1 := block (n:=39) z_1_1_2_1_11_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_99 : safe 1964518205 1942312960 2 99 39 :=
  scan_sound 1964518205 1942312960 2 99 [(3,0),(419976109841,0),(2688411655801,0),(3,0),(65,0),(2806325491201,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3971309116777,0),(3,0),(1809279376993,0),(7,0),(3,0),(3902901455769,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(1144779269593,0),(3,0),(5,0),(5736675875617,0),(3,0),(7,0),(95,0),(3,0),(4414122032889,0),(13,0),(3,0),(11328191492993,0),(5,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1964518205 1942312960 2 := block (n:=39) z_1_1_2_1_12_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_99 : safe 1964518205 1942312960 3 99 39 :=
  scan_sound 1964518205 1942312960 3 99 [(3,0),(12033063879485,0),(65,0),(3,0),(393239027843027,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(268887747218967,0),(3,0),(104586316040267,0),(7,0),(3,0),(115,0),(803363069735539,0),(3,0),(11,0),(5,0),(3,0),(57695114073389,0),(1235,0),(3,0),(5,0),(936488318184277,0),(3,0),(7,0),(555238085580523,0),(3,0),(827981178492767,0),(13,0),(3,0),(1603287621014693,0),(5,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1964518205 1942312960 3 := block (n:=39) z_1_1_2_1_13_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_99 : safe 1964518205 1942312960 4 99 39 :=
  scan_sound 1964518205 1942312960 4 99 [(3,0),(155,0),(7619596970209673,0),(3,0),(41393238751047737,0),(155,0),(3,0),(40409472253359785,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4136631518105193,0),(3,0),(63006869479433881,0),(7,0),(3,0),(89936076809038793,0),(21961417044273849,0),(3,0),(11,0),(5,0),(3,0),(72676264970236985,0),(188771858280603721,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(132878699569891977,0),(13,0),(3,0),(290201415965053657,0),(5,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1964518205 1942312960 4 := block (n:=39) z_1_1_2_1_14_99 (by decide)
private lemma b_1_1_2_1_15 : barrier 1964518205 1942312960 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_16 : barrier 1964518205 1942312960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1964518205 1942312960 [] := by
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

private lemma row_1_1_2_1 : certified 20252765 19819520 [97] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 10209952009 (by decide)) (takeCase (fun _ => quick 1336607658409 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_99 : safe 60900064355 60272399040 1 99 48 :=
  scan_sound 60900064355 60272399040 1 99 [(3,0),(438016539563,0),(65,0),(3,0),(668964772901,0),(809085356659,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1362818509321,0),(3,0),(1521438921725,0),(7,0),(3,0),(115,0),(80303438149,0),(3,0),(11,0),(5,0),(3,0),(510978685019,0),(95,0),(3,0),(5,0),(1702827915811,0),(3,0),(7,0),(710399157277,0),(3,0),(471061466033,0),(13,0),(3,0),(389504460851,0),(5,0),(3,0),(1655704861229,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1819025898569,0),(485,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 60900064355 60272399040 1 := block (n:=48) z_1_1_2_2_11_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_99 : safe 60900064355 60272399040 2 99 48 :=
  scan_sound 60900064355 60272399040 2 99 [(3,0),(57442142813263,0),(9756569145511,0),(3,0),(65,0),(75544442799775,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(156092799828535,0),(3,0),(37073342254591,0),(7,0),(3,0),(28275502654663,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(225553078790023,0),(3,0),(5,0),(86778377454655,0),(3,0),(7,0),(95,0),(3,0),(125141386169383,0),(13,0),(3,0),(151006769011615,0),(5,0),(3,0),(151053295954783,0),(247928524845487,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(23622053315383,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 60900064355 60272399040 2 := block (n:=48) z_1_1_2_2_12_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_99 : safe 60900064355 60272399040 3 99 48 :=
  scan_sound 60900064355 60272399040 3 99 [(3,0),(916845976068131,0),(65,0),(3,0),(5439639194528717,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11491848063079177,0),(3,0),(7678682793802325,0),(7,0),(3,0),(115,0),(1564013836835629,0),(3,0),(11,0),(5,0),(3,0),(38864935437248819,0),(1235,0),(3,0),(5,0),(27061904599149067,0),(3,0),(7,0),(36030827106154933,0),(3,0),(34200378093221057,0),(13,0),(3,0),(26920262197532603,0),(5,0),(3,0),(37917476806261349,0),(65,0),(3,0),(5,0),(11,0),(3,0),(20943667390683593,0),(485,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 60900064355 60272399040 3 := block (n:=48) z_1_1_2_2_13_99 (by decide)
private lemma b_1_1_2_2_14 : barrier 60900064355 60272399040 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_15 : barrier 60900064355 60272399040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 60900064355 60272399040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 60900064355 60272399040 [] := by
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

private lemma row_1_1_2_2 : certified 627835715 615024480 [97] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 122463169399 (by decide)) (takeCase (fun _ => quick 82666219720759 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [97] := branch (takeCase (fun _ => quick 8836994691831 (by decide)) (takeCase (fun _ => quick 535463221018903 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [97] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 97] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_1_3_1 : certified 465813595 455884800 [97] := branch (takeCase (fun _ => quick 692903807 (by decide)) (takeCase (fun _ => quick 864075213791 (by decide)) (takeCase (fun _ => quick 58718630466623 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [97] := branch (takeCase (fun _ => quick 223694140577 (by decide)) (takeCase (fun _ => quick 25542246836801 (by decide)) (takeCase (fun _ => quick 1872793818660833 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [97] := branch (takeCase (fun _ => quick 26560327319777 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 97] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [97] := branch (takeCase (fun _ => quick 129301583065 (by decide)) (takeCase (fun _ => quick 15583222300537 (by decide)) (takeCase (fun _ => quick 568773202669081 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [97] := branch (takeCase (fun _ => quick 4732640503303 (by decide)) (takeCase (fun _ => quick 592540582615591 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 319172214598835 312695516117600 [97] := branch (takeCase (fun _ => quick 4715008719265799 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 97] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 97] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [97] := branch (takeCase (fun _ => quick 95462678408777 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [97] := branch (takeCase (fun _ => quick 2532934481637271 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 97] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [97] := branch (takeCase (fun _ => quick 2005936673681567 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 97] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 97] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 97] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_99 : safe 1622862865 1605832704 1 99 46 :=
  scan_sound 1622862865 1605832704 1 99 [(3,0),(81852697105,0),(13,0),(3,0),(23504950111,0),(8193932393,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(153794448487,0),(7,0),(3,0),(23,0),(3352425407,0),(3,0),(11,0),(5,0),(3,0),(26902376353,0),(19,0),(3,0),(5,0),(114844492025,0),(3,0),(7,0),(257742888647,0),(3,0),(175912569667,0),(13,0),(3,0),(57700299049,0),(5,0),(3,0),(10174915831,0),(13,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1622862865 1605832704 1 := block (n:=46) z_1_2_1_1_11_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_99 : safe 1622862865 1605832704 2 99 46 :=
  scan_sound 1622862865 1605832704 2 99 [(3,0),(15818723637821,0),(15625517691269,0),(3,0),(13,0),(17544637212269,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(874391504717,0),(7,0),(3,0),(28552251351077,0),(13,0),(3,0),(11,0),(5,0),(3,0),(31,0),(4479830193509,0),(3,0),(5,0),(14071641111821,0),(3,0),(7,0),(19,0),(3,0),(18803642726405,0),(13,0),(3,0),(45962254407149,0),(5,0),(3,0),(22267627594925,0),(6883982177693,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1622862865 1605832704 2 := block (n:=46) z_1_2_1_1_12_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_99 : safe 1622862865 1605832704 3 99 46 :=
  scan_sound 1622862865 1605832704 3 99 [(3,0),(1124742998026489,0),(65,0),(3,0),(14087378085079,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1304287765708783,0),(7,0),(3,0),(115,0),(471793821151991,0),(3,0),(11,0),(5,0),(3,0),(365543618481193,0),(247,0),(3,0),(5,0),(572412628253489,0),(3,0),(7,0),(176252715547151,0),(3,0),(154322076666739,0),(13,0),(3,0),(54676265079361,0),(5,0),(3,0),(855591995208991,0),(13,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1622862865 1605832704 3 := block (n:=46) z_1_2_1_1_13_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_99 : safe 1622862865 1605832704 4 99 43 :=
  scan_sound 1622862865 1605832704 4 99 [(3,0),(155,0),(69497262699462485,0),(3,0),(164574734256687173,0),(31,0),(3,0),(34843038270234101,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(77252365407899429,0),(7,0),(3,0),(396185240679392405,0),(69151631090485445,0),(3,0),(11,0),(5,0),(3,0),(389400415173088325,0),(114600446607230741,0),(3,0),(5,0),(31,0),(3,0),(7,0),(31,0),(3,0),(120611874972863573,0),(13,0),(3,0),(1176214626187089509,0),(5,0),(3,0),(390685900093491173,0),(344256087028077509,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1622862865 1605832704 4 := block (n:=43) z_1_2_1_1_14_99 (by decide)
private lemma b_1_2_1_1_15 : barrier 1622862865 1605832704 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_1_16 : barrier 1622862865 1605832704 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1622862865 1605832704 [] := by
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

private lemma row_1_2_1_1 : certified 16730545 16386048 [97] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 55083481301 (by decide)) (takeCase (fun _ => quick 1676446706933 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [97] := branch (takeCase (fun _ => quick 8857804715 (by decide)) (takeCase (fun _ => quick 1017815761931 (by decide)) (takeCase (fun _ => quick 82627757801579 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [97] := branch (takeCase (fun _ => quick 7292887058795 (by decide)) (takeCase (fun _ => quick 666846303804875 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [97] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 97] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [97] := branch (takeCase (fun _ => quick 26450911507 (by decide)) (takeCase (fun _ => quick 1031911806451 (by decide)) (takeCase (fun _ => quick 46330814225107 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [97] := branch (takeCase (fun _ => quick 399845552605 (by decide)) (takeCase (fun _ => quick 104406842817541 (by decide)) (takeCase (fun _ => quick 857483822013709 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [97] := branch (takeCase (fun _ => quick 40554414928189 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 97] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [97] := branch (takeCase (fun _ => quick 15579261029 (by decide)) (takeCase (fun _ => quick 7251483838085 (by decide)) (takeCase (fun _ => quick 163509237143717 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [97] := branch (takeCase (fun _ => quick 4089172775675 (by decide)) (takeCase (fun _ => quick 262542806547419 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [97] := branch (takeCase (fun _ => quick 62405528843963 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 97] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [97] := branch (takeCase (fun _ => quick 9660534898915 (by decide)) (takeCase (fun _ => quick 53285731165123 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [97] := branch (takeCase (fun _ => quick 323144030832445 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 97] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 97] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [97] := branch (takeCase (fun _ => quick 2165053434132403 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 97] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 97] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 97] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_99 : safe 30834394435 30515036160 1 99 47 :=
  scan_sound 30834394435 30515036160 1 99 [(3,0),(481256987083,0),(65,0),(3,0),(370425561349,0),(377066576147,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(405125646185,0),(3,0),(633521362141,0),(7,0),(3,0),(115,0),(523121109797,0),(3,0),(11,0),(5,0),(3,0),(460159660027,0),(95,0),(3,0),(5,0),(318228173891,0),(3,0),(7,0),(571601929469,0),(3,0),(995134688785,0),(13,0),(3,0),(398015801683,0),(5,0),(3,0),(393266433037,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(414570795433,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 30834394435 30515036160 1 := block (n:=47) z_1_3_1_1_11_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_99 : safe 30834394435 30515036160 2 99 47 :=
  scan_sound 30834394435 30515036160 2 99 [(3,0),(10918573348463,0),(50744957336327,0),(3,0),(65,0),(18862255591295,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(96741092606999,0),(3,0),(88012063840031,0),(7,0),(3,0),(83313912952295,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(53917372294055,0),(3,0),(5,0),(30429055394399,0),(3,0),(7,0),(95,0),(3,0),(94497613879943,0),(13,0),(3,0),(55627542729215,0),(5,0),(3,0),(30162679144511,0),(905,0),(3,0),(5,0),(11,0),(3,0),(2015,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 30834394435 30515036160 2 := block (n:=47) z_1_3_1_1_12_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_99 : safe 30834394435 30515036160 3 99 47 :=
  scan_sound 30834394435 30515036160 3 99 [(3,0),(1677601881934915,0),(65,0),(3,0),(2726947610790061,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12090441305747561,0),(3,0),(5890477650105397,0),(7,0),(3,0),(115,0),(1570971331331597,0),(3,0),(11,0),(5,0),(3,0),(15373391806636627,0),(1235,0),(3,0),(5,0),(16178826882132011,0),(3,0),(7,0),(19675221376923029,0),(3,0),(16423245662679841,0),(13,0),(3,0),(6617865239672539,0),(5,0),(3,0),(19607138946469957,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(17499231378997033,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 30834394435 30515036160 3 := block (n:=47) z_1_3_1_1_13_99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_99 : safe 30834394435 30515036160 4 99 2 :=
  scan_sound 30834394435 30515036160 4 99 [(3,0),(155,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 30834394435 30515036160 4 := block (n:=2) z_1_3_1_1_14_99 (by decide)
private lemma b_1_3_1_1_15 : barrier 30834394435 30515036160 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 30834394435 30515036160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 30834394435 30515036160 [] := by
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

private lemma row_1_3_1_1 : certified 317880355 311377920 [97] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 378334347383 (by decide)) (takeCase (fun _ => quick 10638091276247 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [97] := branch (takeCase (fun _ => quick 7639000073 (by decide)) (takeCase (fun _ => quick 7168179318953 (by decide)) (takeCase (fun _ => quick 1154139444676937 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [97] := branch (takeCase (fun _ => quick 27210781289033 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [97] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 97] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [97] := branch (takeCase (fun _ => quick 98712255233 (by decide)) (takeCase (fun _ => quick 2886624034465 (by decide)) (takeCase (fun _ => quick 870017006011969 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [97] := branch (takeCase (fun _ => quick 3959211333727 (by decide)) (takeCase (fun _ => quick 189292111993279 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [97] := branch (takeCase (fun _ => quick 3501794013285151 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 97] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [97] := branch (takeCase (fun _ => quick 1788382172327 (by decide)) (takeCase (fun _ => quick 217859790836231 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [97] := branch (takeCase (fun _ => quick 7152927832697 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 97] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [97] := branch (takeCase (fun _ => quick 44126000376305 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [97] := branch (takeCase (fun _ => quick 1127336558089327 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 97] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 97] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 97] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 97] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (capEnd (by decide)))))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [97] := branch (takeCase (fun _ => quick 339805718381 (by decide)) (takeCase (fun _ => quick 52000947419789 (by decide)) (takeCase (fun _ => quick 274748476510637 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [97] := branch (takeCase (fun _ => quick 15902581868531 (by decide)) (takeCase (fun _ => quick 432590835928019 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [97] := branch (takeCase (fun _ => quick 2858990022225971 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 97] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [97] := branch (takeCase (fun _ => quick 3934658063131 (by decide)) (takeCase (fun _ => quick 507655588355323 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [97] := branch (takeCase (fun _ => quick 110987780086789 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 97] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [97] := branch (takeCase (fun _ => quick 19972157649821 (by decide)) (takeCase (fun _ => quick 1038567406238909 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [97] := branch (takeCase (fun _ => quick 1843880524098755 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 97] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [97] := branch (takeCase (fun _ => quick 5444419111255659 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 97] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 97] := branch (capEnd (by decide))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [31, 97] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 97] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [97] := branch (takeCase (fun _ => quick 2071651592831 (by decide)) (takeCase (fun _ => quick 14105072916191 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [97] := branch (takeCase (fun _ => quick 22989461232545 (by decide)) (takeCase (fun _ => quick 2809795897321025 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 97] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [97] := branch (takeCase (fun _ => quick 39580081295833 (by decide)) (takeCase (fun _ => quick 533397276398713 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [97] := branch (takeCase (fun _ => quick 761223384798343 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 97] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [97] := branch (takeCase (fun _ => quick 474188063626127 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 97] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 97] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 97] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [97] := branch (takeCase (fun _ => quick 47723184054629 (by decide)) (takeCase (fun _ => quick 10116804821221253 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [97] := branch (takeCase (fun _ => quick 3930635763943163 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 97] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [97] := branch (takeCase (fun _ => quick 710751773253091 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 97] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 97] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 97] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [97] := branch (takeCase (fun _ => quick 698680917452711 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 97] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 97] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 97] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 97] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 97] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 97] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 97] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 97] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 97] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 97] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_99 : safe 1110379855 1101864960 1 99 48 :=
  scan_sound 1110379855 1101864960 1 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(26855988217,1),(7,0),(3,0),(115,0),(14326549409,0),(3,0),(11,0),(5,0),(3,0),(3440856319,0),(95,0),(3,0),(5,0),(20780266151,0),(3,0),(7,0),(17089660313,0),(3,0),(28477539997,0),(13,0),(3,0),(2008137847,0),(5,0),(3,0),(35920125289,0),(65,0),(3,0),(5,0),(11,0),(3,0),(2912677717,0),(485,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_195 : safe 1110379855 1101864960 1 195 33 :=
  scan_sound 1110379855 1101864960 1 195 [(3,0),(37128322927,0),(2077988669,0),(3,0),(7,0),(5,0),(3,0),(11,0),(44701725449,0),(3,0),(5,0),(7,0),(3,0),(13,0),(13689267701,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(31936983109,0),(5002241819,0),(3,0),(5,0),(13,0),(3,0),(49258591057,0),(11,0),(3,0),(38477342059,0),(7,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1110379855 1101864960 1 := block (n:=81) (join z_2_1_1_1_11_99 z_2_1_1_1_11_195) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_99 : safe 1110379855 1101864960 2 99 48 :=
  scan_sound 1110379855 1101864960 2 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(261553918163,0),(7,0),(3,0),(1099372187387,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(4783764197819,0),(3,0),(5,0),(5155128267539,0),(3,0),(7,0),(95,0),(3,0),(2274611143451,0),(13,0),(3,0),(2175210231347,0),(5,0),(3,0),(2987356577651,0),(1469435483267,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(5555637297131,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_195 : safe 1110379855 1101864960 2 195 33 :=
  scan_sound 1110379855 1101864960 2 195 [(3,0),(95,0),(5917506997211,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(10931118157739,0),(3,0),(7581337845779,0),(485,0),(3,0),(5575931250875,0),(5,0),(3,0),(95,0),(10842835568843,0),(3,0),(5,0),(13,0),(3,0),(11236578755363,0),(11,0),(3,0),(12622469872235,0),(7,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1110379855 1101864960 2 := block (n:=81) (join z_2_1_1_1_12_99 z_2_1_1_1_12_195) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_99 : safe 1110379855 1101864960 3 99 48 :=
  scan_sound 1110379855 1101864960 3 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(170295475133809,0),(7,0),(3,0),(115,0),(172576033197929,0),(3,0),(11,0),(5,0),(3,0),(191642178233719,0),(1235,0),(3,0),(5,0),(822208099801967,0),(3,0),(7,0),(301799224915793,0),(3,0),(692349036438637,0),(13,0),(3,0),(764456911973983,0),(5,0),(3,0),(580353063478849,0),(65,0),(3,0),(5,0),(11,0),(3,0),(203874456723157,0),(485,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_195 : safe 1110379855 1101864960 3 195 33 :=
  scan_sound 1110379855 1101864960 3 195 [(3,0),(933197886166087,0),(1085027618721869,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1614090921052193,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2200679204572853,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(960967123993979,0),(3,0),(5,0),(13,0),(3,0),(2943732683234809,0),(11,0),(3,0),(3667380731989867,0),(7,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1110379855 1101864960 3 := block (n:=81) (join z_2_1_1_1_13_99 z_2_1_1_1_13_195) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_99 : safe 1110379855 1101864960 4 99 48 :=
  scan_sound 1110379855 1101864960 4 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(30700769620811771,0),(7,0),(3,0),(28119494635724939,0),(8540730188872283,0),(3,0),(11,0),(5,0),(3,0),(84967328519286491,0),(23858138779737611,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(32109532079161547,0),(13,0),(3,0),(117823291893035195,0),(5,0),(3,0),(208791398569578299,0),(18382678941863771,0),(3,0),(5,0),(11,0),(3,0),(116649338127454571,0),(120045295823957867,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_195 : safe 1110379855 1101864960 4 195 2 :=
  scan_sound 1110379855 1101864960 4 195 [(3,0),(40214073333094811,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1110379855 1101864960 4 := block (n:=50) (join z_2_1_1_1_14_99 z_2_1_1_1_14_195) (by decide)
private lemma b_2_1_1_1_15 : barrier 1110379855 1101864960 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_16 : barrier 1110379855 1101864960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1110379855 1101864960 [] := by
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

private lemma row_2_1_1_1 : certified 11447215 11243520 [97] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 14484214859 (by decide)) (takeCase (fun _ => quick 724278977579 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_99 : safe 34421775505 34192247040 1 99 48 :=
  scan_sound 34421775505 34192247040 1 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(247897321249,0),(95,0),(3,0),(5,0),(765528560249,0),(3,0),(7,0),(239695074119,0),(3,0),(301765085635,0),(13,0),(3,0),(465383239849,0),(5,0),(3,0),(974243206519,0),(65,0),(3,0),(5,0),(11,0),(3,0),(701221294603,0),(485,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_195 : safe 34421775505 34192247040 1 195 48 :=
  scan_sound 34421775505 34192247040 1 195 [(3,0),(410353025713,0),(783546334499,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1021208237015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1079473063787,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1551994016539,0),(681896320901,0),(3,0),(5,0),(13,0),(3,0),(1427446675087,0),(11,0),(3,0),(551634748213,0),(7,0),(3,0),(1230643375075,0),(5,0),(3,0),(508722850249,0),(615342525563,0),(3,0),(5,0),(1178122309793,0),(3,0),(314114242429,0),(1451426499311,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_291 : safe 34421775505 34192247040 1 291 5 :=
  scan_sound 34421775505 34192247040 1 291 [(3,0),(1176757734865,0),(5,0),(3,0),(13,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 34421775505 34192247040 1 := block (n:=101) (join z_2_1_1_2_11_99 (join z_2_1_1_2_11_195 z_2_1_1_2_11_291)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_99 : safe 34421775505 34192247040 2 99 48 :=
  scan_sound 34421775505 34192247040 2 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(114061175149541,0),(3,0),(5,0),(61959790233485,0),(3,0),(7,0),(95,0),(3,0),(6424667025029,0),(13,0),(3,0),(140592236910701,0),(5,0),(3,0),(64589057831981,0),(8609804921117,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(5835433500341,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_195 : safe 34421775505 34192247040 2 195 48 :=
  scan_sound 34421775505 34192247040 2 195 [(3,0),(95,0),(135558843078341,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(269134715719157,0),(3,0),(182531117540237,0),(485,0),(3,0),(45855333205733,0),(5,0),(3,0),(95,0),(256421357741525,0),(3,0),(5,0),(13,0),(3,0),(122710327820669,0),(11,0),(3,0),(325471307563061,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(325285153408469,0),(3,0),(5,0),(95,0),(3,0),(471946579911941,0),(106082068546493,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_291 : safe 34421775505 34192247040 2 291 5 :=
  scan_sound 34421775505 34192247040 2 291 [(3,0),(281137432642109,0),(5,0),(3,0),(13,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 34421775505 34192247040 2 := block (n:=101) (join z_2_1_1_2_12_99 (join z_2_1_1_2_12_195 z_2_1_1_2_12_291)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_99 : safe 34421775505 34192247040 3 99 48 :=
  scan_sound 34421775505 34192247040 3 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(1235,0),(3,0),(5,0),(13139620728097457,0),(3,0),(7,0),(10948305245698703,0),(3,0),(20094840688171507,0),(13,0),(3,0),(8814924543279553,0),(5,0),(3,0),(4285332085669279,0),(65,0),(3,0),(5,0),(11,0),(3,0),(18953172960932491,0),(485,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_195 : safe 34421775505 34192247040 3 195 48 :=
  scan_sound 34421775505 34192247040 3 195 [(3,0),(25706391268784857,0),(9599742875169299,0),(3,0),(7,0),(5,0),(3,0),(11,0),(50419325097306047,0),(3,0),(5,0),(7,0),(3,0),(13,0),(69504621823166123,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(15118959842778917,0),(3,0),(5,0),(13,0),(3,0),(52618573074751207,0),(11,0),(3,0),(80801631582274357,0),(7,0),(3,0),(101652945696043603,0),(5,0),(3,0),(485,0),(116841286291636955,0),(3,0),(5,0),(59850657987449897,0),(3,0),(65,0),(90017044848368903,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_291 : safe 34421775505 34192247040 3 291 5 :=
  scan_sound 34421775505 34192247040 3 291 [(3,0),(43856229176801593,0),(5,0),(3,0),(13,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 34421775505 34192247040 3 := block (n:=101) (join z_2_1_1_2_13_99 (join z_2_1_1_2_13_195 z_2_1_1_2_13_291)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_99 : safe 34421775505 34192247040 4 99 1 :=
  scan_sound 34421775505 34192247040 4 99 [(3,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 34421775505 34192247040 4 := block (n:=1) z_2_1_1_2_14_99 (by decide)
private lemma b_2_1_1_2_15 : barrier 34421775505 34192247040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 34421775505 34192247040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 34421775505 34192247040 [] := by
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

private lemma row_2_1_1_2 : certified 354863665 348900480 [97] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 472818447701 (by decide)) (takeCase (fun _ => quick 61461199150709 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [97] := branch (takeCase (fun _ => quick 3785200469621 (by decide)) (takeCase (fun _ => quick 540638538384533 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [97] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 327724046764465 322227736456320 [97] := branch (takeCase (fun _ => quick 2485552605466037 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 97] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_99 : safe 25538736665 25388805120 1 99 48 :=
  scan_sound 25538736665 25388805120 1 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(453071181473,0),(5,0),(3,0),(619492404863,0),(65,0),(3,0),(5,0),(11,0),(3,0),(219119903603,0),(485,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_195 : safe 25538736665 25388805120 1 195 48 :=
  scan_sound 25538736665 25388805120 1 195 [(3,0),(348076548713,0),(41290515403,0),(3,0),(7,0),(5,0),(3,0),(11,0),(573575125471,0),(3,0),(5,0),(7,0),(3,0),(13,0),(552000349651,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(636062781443,0),(279428472733,0),(3,0),(5,0),(13,0),(3,0),(377700372695,0),(11,0),(3,0),(928779709901,0),(7,0),(3,0),(1276317359243,0),(5,0),(3,0),(1122358773953,0),(1126367237731,0),(3,0),(5,0),(1036086816985,0),(3,0),(846200670677,0),(422121558583,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_291 : safe 25538736665 25388805120 1 291 25 :=
  scan_sound 25538736665 25388805120 1 291 [(3,0),(347578738313,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(292131630079,0),(3,0),(65,0),(118040844853,0),(3,0),(48986714321,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1034731046215,0),(3,0),(5,0),(845,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 25538736665 25388805120 1 := block (n:=121) (join z_2_1_2_1_11_99 (join z_2_1_2_1_11_195 z_2_1_2_1_11_291)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_99 : safe 25538736665 25388805120 2 99 48 :=
  scan_sound 25538736665 25388805120 2 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(28949584350277,0),(5,0),(3,0),(117534820984069,0),(64954457419381,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(135164322146125,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_195 : safe 25538736665 25388805120 2 195 48 :=
  scan_sound 25538736665 25388805120 2 195 [(3,0),(95,0),(162537883434205,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(213382016247181,0),(3,0),(25000961911141,0),(485,0),(3,0),(166411884639997,0),(5,0),(3,0),(95,0),(91908022971757,0),(3,0),(5,0),(13,0),(3,0),(40639655692501,0),(11,0),(3,0),(23631957326029,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(273806586684781,0),(3,0),(5,0),(95,0),(3,0),(161254956454429,0),(356768013444373,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_291 : safe 25538736665 25388805120 2 291 25 :=
  scan_sound 25538736665 25388805120 2 291 [(3,0),(262615482441877,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(285326942942725,0),(3,0),(95,0),(494751324916957,0),(3,0),(242766803835685,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(262298216035957,0),(3,0),(5,0),(465641630800813,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 25538736665 25388805120 2 := block (n:=121) (join z_2_1_2_1_12_99 (join z_2_1_2_1_12_195 z_2_1_2_1_12_291)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_99 : safe 25538736665 25388805120 3 99 48 :=
  scan_sound 25538736665 25388805120 3 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(6948321899989241,0),(5,0),(3,0),(22657118730668903,0),(65,0),(3,0),(5,0),(11,0),(3,0),(34524818548629491,0),(485,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_195 : safe 25538736665 25388805120 3 195 48 :=
  scan_sound 25538736665 25388805120 3 195 [(3,0),(9593726783806289,0),(23291280094195003,0),(3,0),(7,0),(5,0),(3,0),(11,0),(333949358580871,0),(3,0),(5,0),(7,0),(3,0),(13,0),(3110877104093971,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(25197976478920765,0),(3,0),(5,0),(13,0),(3,0),(36326134404279407,0),(11,0),(3,0),(47019739695303629,0),(7,0),(3,0),(7226243332660091,0),(5,0),(3,0),(485,0),(88539535289364931,0),(3,0),(5,0),(23337277834855969,0),(3,0),(65,0),(63245349189486991,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_291 : safe 25538736665 25388805120 3 291 24 :=
  scan_sound 25538736665 25388805120 3 291 [(3,0),(16668624313209521,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(485,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(180336395272112959,0),(3,0),(5,0),(845,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 25538736665 25388805120 3 := block (n:=120) (join z_2_1_2_1_13_99 (join z_2_1_2_1_13_195 z_2_1_2_1_13_291)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_99 : safe 25538736665 25388805120 4 99 4 :=
  scan_sound 25538736665 25388805120 4 99 [(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 25538736665 25388805120 4 := block (n:=4) z_2_1_2_1_14_99 (by decide)
private lemma b_2_1_2_1_15 : barrier 25538736665 25388805120 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 25538736665 25388805120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 25538736665 25388805120 [] := by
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

private lemma row_2_1_2_1 : certified 263285945 259069440 [97] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 323591195629 (by decide)) (takeCase (fun _ => quick 12454965914893 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [97] := branch (takeCase (fun _ => quick 80585254579 (by decide)) (takeCase (fun _ => quick 9345404665411 (by decide)) (takeCase (fun _ => quick 662024616093523 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [97] := branch (takeCase (fun _ => quick 139378429333747 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [97] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 97] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [97] := branch (takeCase (fun _ => quick 55629164219 (by decide)) (takeCase (fun _ => quick 5024483546267 (by decide)) (takeCase (fun _ => quick 200861140878971 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [97] := branch (takeCase (fun _ => quick 2506586794469 (by decide)) (takeCase (fun _ => quick 333614280402437 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [97] := branch (takeCase (fun _ => quick 1811696853275429 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 97] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [97] := branch (takeCase (fun _ => quick 1060098035965 (by decide)) (takeCase (fun _ => quick 202430082538525 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [97] := branch (takeCase (fun _ => quick 33827579733571 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 97] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [97] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [97] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 97] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [97] := branch (takeCase (fun _ => quick 1413492191331373 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 97] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 97] := branch (capEnd (by decide))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [31, 97] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 97] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_99 : safe 21097217245 20990527488 1 99 48 :=
  scan_sound 21097217245 20990527488 1 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_195 : safe 21097217245 20990527488 1 195 48 :=
  scan_sound 21097217245 20990527488 1 195 [(3,0),(2038391944885,0),(796235797871,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1795504561139,0),(3,0),(5,0),(7,0),(3,0),(13,0),(3782877762263,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(235786602823,0),(863371496921,0),(3,0),(5,0),(13,0),(3,0),(2880861008779,0),(11,0),(3,0),(1853593202761,0),(7,0),(3,0),(2817414610735,0),(5,0),(3,0),(758209618477,0),(3671768956967,0),(3,0),(5,0),(3519489100901,0),(3,0),(62051815345,0),(2521287747947,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_291 : safe 21097217245 20990527488 1 291 48 :=
  scan_sound 21097217245 20990527488 1 291 [(3,0),(5184924432469,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(3090509005715,0),(3,0),(13,0),(614069303441,0),(3,0),(2451500728573,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(3742064858939,0),(3,0),(5,0),(169,0),(3,0),(11,0),(7,0),(3,0),(3446359522603,0),(602571709661,0),(3,0),(6852110158057,0),(5,0),(3,0),(332380447183,0),(19,0),(3,0),(5,0),(23,0),(3,0),(7,0),(281750678021,0),(3,0),(13,0),(95,0),(3,0),(3898466380087,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_387 : safe 21097217245 20990527488 1 387 4 :=
  scan_sound 21097217245 20990527488 1 387 [(3,0),(65,0),(17,0),(3,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 21097217245 20990527488 1 := block (n:=148) (join (join z_2_2_1_1_11_99 z_2_2_1_1_11_195) (join z_2_2_1_1_11_291 z_2_2_1_1_11_387)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_99 : safe 21097217245 20990527488 2 99 48 :=
  scan_sound 21097217245 20990527488 2 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_195 : safe 21097217245 20990527488 2 195 48 :=
  scan_sound 21097217245 20990527488 2 195 [(3,0),(0,0),(249478951900697,0),(3,0),(7,0),(5,0),(3,0),(11,0),(403,0),(3,0),(5,0),(7,0),(3,0),(13,0),(195393122446601,0),(3,0),(464286737926145,0),(97,0),(3,0),(136415266243001,0),(5,0),(3,0),(19,0),(488132028158825,0),(3,0),(5,0),(13,0),(3,0),(1105827421938353,0),(11,0),(3,0),(767231819288393,0),(7,0),(3,0),(13,0),(5,0),(3,0),(13,0),(1454732933130089,0),(3,0),(5,0),(19,0),(3,0),(855581142978137,0),(709948304698865,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_291 : safe 21097217245 20990527488 2 291 48 :=
  scan_sound 21097217245 20990527488 2 291 [(3,0),(1757700063449969,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1556684815324193,0),(3,0),(19,0),(380040424669721,0),(3,0),(1212539856478913,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(762089654797265,0),(3,0),(5,0),(253694450756777,0),(3,0),(11,0),(7,0),(3,0),(13,0),(19,0),(3,0),(19,0),(5,0),(3,0),(1090145608084313,0),(19,0),(3,0),(5,0),(13,0),(3,0),(7,0),(13,0),(3,0),(13,0),(596049986734001,0),(3,0),(907613458594889,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_387 : safe 21097217245 20990527488 2 387 4 :=
  scan_sound 21097217245 20990527488 2 387 [(3,0),(3141390272887217,0),(17,0),(3,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 21097217245 20990527488 2 := block (n:=148) (join (join z_2_2_1_1_12_99 z_2_2_1_1_12_195) (join z_2_2_1_1_12_291 z_2_2_1_1_12_387)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_99 : safe 21097217245 20990527488 3 99 48 :=
  scan_sound 21097217245 20990527488 3 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_195 : safe 21097217245 20990527488 3 195 48 :=
  scan_sound 21097217245 20990527488 3 195 [(3,0),(0,0),(10226604433308191,0),(3,0),(7,0),(5,0),(3,0),(11,0),(197796956724782459,0),(3,0),(5,0),(7,0),(3,0),(13,0),(18869582243405591,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(78344683155718649,0),(3,0),(5,0),(13,0),(3,0),(182458362882810691,0),(11,0),(3,0),(36224654562823753,0),(7,0),(3,0),(51760658619214687,0),(5,0),(3,0),(485,0),(393536141637953543,0),(3,0),(5,0),(48696646574175245,0),(3,0),(13,0),(80106288480045539,0),(3,0),(7,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_291 : safe 21097217245 20990527488 3 291 32 :=
  scan_sound 21097217245 20990527488 3 291 [(3,0),(69754506418634077,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(485,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(239589993455714771,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(93665485653264163,0),(51553721667521141,0),(3,0),(177279038300632105,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 21097217245 20990527488 3 := block (n:=128) (join z_2_2_1_1_13_99 (join z_2_2_1_1_13_195 z_2_2_1_1_13_291)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_99 : safe 21097217245 20990527488 4 99 6 :=
  scan_sound 21097217245 20990527488 4 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 21097217245 20990527488 4 := block (n:=6) z_2_2_1_1_14_99 (by decide)
private lemma b_2_2_1_1_15 : barrier 21097217245 20990527488 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 21097217245 20990527488 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 21097217245 20990527488 [] := by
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

private lemma row_2_2_1_1 : certified 217497085 214189056 [97] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 1554355260905 (by decide)) (takeCase (fun _ => quick 10723182829193 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [97] := branch (takeCase (fun _ => quick 101164751831 (by decide)) (takeCase (fun _ => quick 56998670779223 (by decide)) (takeCase (fun _ => quick 337684464785111 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [97] := branch (takeCase (fun _ => quick 31346901149975 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [97] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 97] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [97] := branch (takeCase (fun _ => quick 22568241823 (by decide)) (takeCase (fun _ => quick 10374481429759 (by decide)) (takeCase (fun _ => quick 885874966364767 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [97] := branch (takeCase (fun _ => quick 3740291694193 (by decide)) (takeCase (fun _ => quick 986025459965569 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [97] := branch (takeCase (fun _ => quick 585157455516913 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 97] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [97] := branch (takeCase (fun _ => quick 1389131963321 (by decide)) (takeCase (fun _ => quick 165959085089369 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [97] := branch (takeCase (fun _ => quick 61813119648167 (by decide)) (takeCase (fun _ => quick 5611726230028295 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 97] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [97] := branch (takeCase (fun _ => quick 157667126238127 (by decide)) (takeCase (fun _ => quick 23344993788795535 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [97] := branch (takeCase (fun _ => quick 6015836596160905 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 97] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [97] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 97] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 97] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 97] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [97] := branch (takeCase (fun _ => quick 74073683123 (by decide)) (takeCase (fun _ => quick 6047233727891 (by decide)) (takeCase (fun _ => quick 144076014252659 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [97] := branch (takeCase (fun _ => quick 2228450375405 (by decide)) (takeCase (fun _ => quick 110077826153741 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [97] := branch (takeCase (fun _ => quick 1336122986310701 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 97] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [97] := branch (takeCase (fun _ => quick 1751478664645 (by decide)) (takeCase (fun _ => quick 11240514085861 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [97] := branch (takeCase (fun _ => quick 22434857576923 (by decide)) (takeCase (fun _ => quick 5047948023494011 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 97] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [97] := branch (takeCase (fun _ => quick 27560525465219 (by decide)) (takeCase (fun _ => quick 4080493328515427 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [97] := branch (takeCase (fun _ => quick 73900083206429 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 97] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [97] := branch (takeCase (fun _ => quick 771470788455541 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 97] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 97] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 97] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [97] := branch (takeCase (fun _ => quick 5811295284449 (by decide)) (takeCase (fun _ => quick 434494757623937 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [97] := branch (takeCase (fun _ => quick 229182847130495 (by decide)) (takeCase (fun _ => quick 16825263378019775 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 97] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [97] := branch (takeCase (fun _ => quick 165679373145799 (by decide)) (takeCase (fun _ => quick 11076335636549671 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [97] := branch (takeCase (fun _ => quick 1293207344943097 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 97] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [97] := branch (takeCase (fun _ => quick 440520102628817 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 97] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 97] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 97] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [97] := branch (takeCase (fun _ => quick 22578758772155 (by decide)) (takeCase (fun _ => quick 558904964881307 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [97] := branch (takeCase (fun _ => quick 857121301236197 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 97] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [97] := branch (takeCase (fun _ => quick 612230104562173 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 97] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 97] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 97] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [97] := branch (takeCase (fun _ => quick 1961010654431417 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 97] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 97] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 97] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 97] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 97] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 97] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 97] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 97] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 97] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 97] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_99 : safe 14434938115 14330265600 1 99 48 :=
  scan_sound 14434938115 14330265600 1 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(196564271333,0),(3,0),(11,0),(5,0),(3,0),(29874696763,0),(95,0),(3,0),(5,0),(125360102531,0),(3,0),(7,0),(407526763709,0),(3,0),(358224407761,0),(13,0),(3,0),(177614478739,0),(5,0),(3,0),(452374011853,0),(65,0),(3,0),(5,0),(11,0),(3,0),(96052122217,0),(485,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_195 : safe 14434938115 14330265600 1 195 41 :=
  scan_sound 14434938115 14330265600 1 195 [(3,0),(50965144171,0),(54053500913,0),(3,0),(7,0),(5,0),(3,0),(11,0),(367902360557,0),(3,0),(5,0),(7,0),(3,0),(13,0),(467630906249,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(231600139033,0),(6863327687,0),(3,0),(5,0),(13,0),(3,0),(304522390357,0),(11,0),(3,0),(672185607511,0),(7,0),(3,0),(418652137009,0),(5,0),(3,0),(734446055923,0),(402232279097,0),(3,0),(5,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 14434938115 14330265600 1 := block (n:=89) (join z_3_1_1_1_11_99 z_3_1_1_1_11_195) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_99 : safe 14434938115 14330265600 2 99 48 :=
  scan_sound 14434938115 14330265600 2 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(38365238099687,0),(3,0),(5,0),(2028083804063,0),(3,0),(7,0),(95,0),(3,0),(57017552330183,0),(13,0),(3,0),(62981516844863,0),(5,0),(3,0),(39493729066367,0),(70717815902927,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(34761474148823,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_195 : safe 14434938115 14330265600 2 195 41 :=
  scan_sound 14434938115 14330265600 2 195 [(3,0),(95,0),(77492356643207,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(105810634811543,0),(3,0),(110925979941023,0),(485,0),(3,0),(90365096022503,0),(5,0),(3,0),(95,0),(68793520963127,0),(3,0),(5,0),(13,0),(3,0),(77263645225967,0),(11,0),(3,0),(125092351479383,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(32775605443127,0),(3,0),(5,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 14434938115 14330265600 2 := block (n:=89) (join z_3_1_1_1_12_99 z_3_1_1_1_12_195) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_99 : safe 14434938115 14330265600 3 99 48 :=
  scan_sound 14434938115 14330265600 3 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(6049964980672973,0),(3,0),(11,0),(5,0),(3,0),(4189287913494163,0),(1235,0),(3,0),(5,0),(2179560242622059,0),(3,0),(7,0),(1504187982036821,0),(3,0),(3401814282452449,0),(13,0),(3,0),(7763920579043611,0),(5,0),(3,0),(2631549640867333,0),(65,0),(3,0),(5,0),(11,0),(3,0),(15564705605345257,0),(485,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_195 : safe 14434938115 14330265600 3 195 41 :=
  scan_sound 14434938115 14330265600 3 195 [(3,0),(13043357159341219,0),(5032918640034113,0),(3,0),(7,0),(5,0),(3,0),(11,0),(12358634391949157,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21970904329631561,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0),(31592150861164967,0),(3,0),(5,0),(13,0),(3,0),(5685612888829597,0),(11,0),(3,0),(17497697645999959,0),(7,0),(3,0),(38828888948152321,0),(5,0),(3,0),(485,0),(3738183024657497,0),(3,0),(5,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 14434938115 14330265600 3 := block (n:=89) (join z_3_1_1_1_13_99 z_3_1_1_1_13_195) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_99 : safe 14434938115 14330265600 4 99 10 :=
  scan_sound 14434938115 14330265600 4 99 [(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 14434938115 14330265600 4 := block (n:=10) z_3_1_1_1_14_99 (by decide)
private lemma b_3_1_1_1_15 : barrier 14434938115 14330265600 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 14434938115 14330265600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 14434938115 14330265600 [] := by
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

private lemma row_3_1_1_1 : certified 148813795 146227200 [97] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 69895378871 (by decide)) (takeCase (fun _ => quick 23474949861143 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [97] := branch (takeCase (fun _ => quick 19784723657 (by decide)) (takeCase (fun _ => quick 5406587177321 (by decide)) (takeCase (fun _ => quick 170214178425353 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [97] := branch (takeCase (fun _ => quick 41637398267657 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [97] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 97] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [97] := branch (takeCase (fun _ => quick 58333138369 (by decide)) (takeCase (fun _ => quick 2008729033057 (by decide)) (takeCase (fun _ => quick 51832864221441 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [97] := branch (takeCase (fun _ => quick 1035399754399 (by decide)) (takeCase (fun _ => quick 31464015243007 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [97] := branch (takeCase (fun _ => quick 1038771929764959 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 97] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [97] := branch (takeCase (fun _ => quick 472942768103 (by decide)) (takeCase (fun _ => quick 146502713603399 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [97] := branch (takeCase (fun _ => quick 29001974310713 (by decide)) (takeCase (fun _ => quick 3868599399776729 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 97] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [97] := branch (takeCase (fun _ => quick 4957411918001 (by decide)) (takeCase (fun _ => quick 1015813062533713 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [97] := branch (takeCase (fun _ => quick 39499605893551 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 97] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [97] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 97] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 97] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 97] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [97] := branch (takeCase (fun _ => quick 22426395437 (by decide)) (takeCase (fun _ => quick 2304795735629 (by decide)) (takeCase (fun _ => quick 284344929672557 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [97] := branch (takeCase (fun _ => quick 96765825587 (by decide)) (takeCase (fun _ => quick 70601265589907 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [97] := branch (takeCase (fun _ => quick 1516666811123 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 97] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [97] := branch (takeCase (fun _ => quick 674057511259 (by decide)) (takeCase (fun _ => quick 62450324099899 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [97] := branch (takeCase (fun _ => quick 35528291013637 (by decide)) (takeCase (fun _ => quick 3769948723132597 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 97] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [97] := branch (takeCase (fun _ => quick 8683238200157 (by decide)) (takeCase (fun _ => quick 2733857552311421 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [97] := branch (takeCase (fun _ => quick 510354926768387 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 97] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [97] := branch (takeCase (fun _ => quick 432564119803051 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 97] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 97] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 97] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [97] := branch (takeCase (fun _ => quick 355145439167 (by decide)) (takeCase (fun _ => quick 49703243238431 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [97] := branch (takeCase (fun _ => quick 2005946137697 (by decide)) (takeCase (fun _ => quick 359658715985921 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 97] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [97] := branch (takeCase (fun _ => quick 3879794525849 (by decide)) (takeCase (fun _ => quick 501942517285177 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [97] := branch (takeCase (fun _ => quick 376981847164999 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 97] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [97] := branch (takeCase (fun _ => quick 139270373436623 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 97] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 97] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 97] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [97] := branch (takeCase (fun _ => quick 13100459472677 (by decide)) (takeCase (fun _ => quick 983106927951173 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [97] := branch (takeCase (fun _ => quick 480863861109563 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 97] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [97] := branch (takeCase (fun _ => quick 195591161700387 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 97] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 97] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 97] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [97] := branch (takeCase (fun _ => quick 21444594746087 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 97] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 97] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 97] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 97] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 97] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 97] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 97] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 97] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 97] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 97] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [97] := branch (takeCase (fun _ => quick 27067535603 (by decide)) (takeCase (fun _ => quick 1168043188691 (by decide)) (takeCase (fun _ => quick 151879947075251 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [97] := branch (takeCase (fun _ => quick 1045464813485 (by decide)) (takeCase (fun _ => quick 2019873327053 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [97] := branch (takeCase (fun _ => quick 125589593127149 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 97] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [97] := branch (takeCase (fun _ => quick 332195914629 (by decide)) (takeCase (fun _ => quick 48749526892453 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [97] := branch (takeCase (fun _ => quick 12575372890651 (by decide)) (takeCase (fun _ => quick 774068656499659 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 97] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [97] := branch (takeCase (fun _ => quick 18789110283971 (by decide)) (takeCase (fun _ => quick 1904160019022243 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [97] := branch (takeCase (fun _ => quick 311633072041181 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 97] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [97] := branch (takeCase (fun _ => quick 170415588918837 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 97] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 97] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 97] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [97] := branch (takeCase (fun _ => quick 3066050953121 (by decide)) (takeCase (fun _ => quick 49524286443329 (by decide)) (takeCase (fun _ => quick 190682867645153 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [97] := branch (takeCase (fun _ => quick 62399683790783 (by decide)) (takeCase (fun _ => quick 4674150172211135 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [97] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 97] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [97] := branch (takeCase (fun _ => quick 46366811632135 (by decide)) (takeCase (fun _ => quick 1814040132785383 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [97] := branch (takeCase (fun _ => quick 164715945150265 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 97] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [97] := branch (takeCase (fun _ => quick 291124837559441 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 97] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 97] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 97] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [97] := branch (takeCase (fun _ => quick 13078298048507 (by decide)) (takeCase (fun _ => quick 1159655823607259 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [97] := branch (takeCase (fun _ => quick 307887602630309 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 97] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [97] := branch (takeCase (fun _ => quick 212859302179261 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 97] := branch (takeCase row_4_3_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 97] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 97] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [97] := branch (takeCase (fun _ => quick 451071231772025 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 97] := branch (takeCase row_4_4_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [97] := branch (takeCase (fun _ => quick 9407091826439407 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 97] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 97] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 97] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [97] := branch (takeCase (fun _ => quick 760555991023043 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 97] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 97] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 97] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 97] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 97] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 97] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 97] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 97] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (capEnd (by decide))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [97] := branch (takeCase (fun _ => quick 379651454207 (by decide)) (takeCase (fun _ => quick 45054194119007 (by decide)) (takeCase (fun _ => quick 3350633130936767 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [97] := branch (takeCase (fun _ => quick 14113461837089 (by decide)) (takeCase (fun _ => quick 177333480382913 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 97] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [97] := branch (takeCase (fun _ => quick 1440688603993 (by decide)) (takeCase (fun _ => quick 1068507861000697 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [97] := branch (takeCase (fun _ => quick 153182829515719 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 97] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [97] := branch (takeCase (fun _ => quick 12669676877327 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 97] := branch (takeCase row_5_1_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [97] := branch (takeCase (fun _ => quick 760130393992393 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 97] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 97] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 97] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [97] := branch (takeCase (fun _ => quick 16380547972325 (by decide)) (takeCase (fun _ => quick 759772441928453 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [97] := branch (takeCase (fun _ => quick 427343823649019 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 97] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [97] := branch (takeCase (fun _ => quick 714668332871779 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 340700701266185 336618611779464 [97] := branch (takeCase (fun _ => quick 30107504334407341 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 97] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [97] := branch (takeCase (fun _ => quick 3210358823758229 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 97] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 97] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 97] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [97] := branch (takeCase (fun _ => quick 164958550527527 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [97] := branch (takeCase (fun _ => quick 4452061932262649 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 97] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [97] := branch (takeCase (fun _ => quick 1949949434780785 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 97] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 97] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 97] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [97] := branch (takeCase (fun _ => quick 4690334242894877 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 97] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 97] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 97] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 97] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 97] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 97] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 97] := branch (takeCase row_5_6_1 (capEnd (by decide)))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 97] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [97] := branch (takeCase (fun _ => quick 3516221667899 (by decide)) (takeCase (fun _ => quick 244760368136219 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [97] := branch (takeCase (fun _ => quick 184641671451749 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 314193095218015 309064050647040 [97] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 97] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [97] := branch (takeCase (fun _ => quick 19009473940861 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [97] := branch (takeCase (fun _ => quick 1566641168658115 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 97] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [97] := branch (takeCase (fun _ => quick 2848103859301259 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 97] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 97] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 97] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [97] := branch (takeCase (fun _ => quick 103090305540665 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [97] := branch (takeCase (fun _ => quick 16924836920371943 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 97] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [97] := branch (takeCase (fun _ => quick 11902360350660655 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 97] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 97] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 97] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [97] := branch (takeCase (fun _ => quick 1217917995845123 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 97] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 97] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 97] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 97] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 97] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (capEnd (by decide))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 97] := branch (capEnd (by decide))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [31, 97] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 97] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 97] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 97] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 97] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [97] := branch (takeCase (fun _ => quick 72361395407207 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [97] := branch (takeCase (fun _ => quick 198815244748217 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 97] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [97] := branch (takeCase (fun _ => quick 540576216810289 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 97] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 97] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 97] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [97] := branch (takeCase (fun _ => quick 1016290029503453 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 97] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 97] := branch (capEnd (by decide))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [31, 97] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 97] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 97] := branch (capEnd (by decide))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 97] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 97] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 97] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 97] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 97] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 97] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 97] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [97] := branch (takeCase (fun _ => quick 297718226705987 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 97] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 97] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 97] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 97] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 97] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 97] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 97] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 97] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 97] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 97] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 97] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 97] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 97] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 97] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 97] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 97] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 97] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 97] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 97] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 97] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 97] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 97] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 97] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 97] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 97] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 97] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 97] := branch (takeCase row_12_1 (capEnd (by decide)))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 31, 97] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 97] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 97] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 97] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 93, 95, 97, 115, 155, 195, 247, 285, 291, 299, 345, 403, 437, 465, 485, 589, 713, 741, 897, 1209, 1235, 1261, 1311, 1455, 1495, 1767, 1843, 2015, 2139, 2185, 2231, 2945, 3007, 3565, 3705, 3783, 4485, 5529, 5681, 6045, 6305, 6555, 6693, 7657, 8835, 9021, 9215, 9269, 10695, 11155, 13547, 15035, 17043, 18915, 22971, 23959, 27645, 27807, 28405, 29003, 33465, 38285, 39091, 40641, 42389, 45105, 46345, 57133, 67735, 69161, 71877, 85215, 87009, 114855, 117273, 119795, 127167, 139035, 145015, 171399, 176111, 195455, 203205, 207483, 211945, 285665, 345805, 359385, 435045, 528333, 551057, 586365, 635835, 742729, 856995, 880555, 899093, 1037415, 1314059, 1653171, 2228187, 2641665, 2697279, 2755285, 3713645, 3942177, 4495465, 6570295, 8265855, 11140935, 13486395, 17082767, 19710885, 51248301, 85413835]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 256241505 31 31 249532575 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 99 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*97^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*97^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 97 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 256241505 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 97))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 99^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 99^8 ≤ m := by
      rw [show 99^8=99^7*99 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 256241505*99^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 99 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 99) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=97) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*97^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (97^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 97)]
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
  have lim : 3*N*99^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 256241505 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*97^(h-1)*m
  have en : 3*N*m = 256241505*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 97) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (51248301*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 256241505*M = 51248301*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (51248301*M) := (show Odd 51248301 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 97 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (97, 1, false)] 99 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*97^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := caseK
