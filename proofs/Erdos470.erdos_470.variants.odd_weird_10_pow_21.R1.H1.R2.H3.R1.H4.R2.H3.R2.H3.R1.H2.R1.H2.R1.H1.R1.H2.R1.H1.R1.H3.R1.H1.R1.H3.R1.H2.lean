import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
  10^21 ≤ 3*N*u*(3000000*61) ∨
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
  rcases checks with size|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (pu.trans (Nat.le_self_pow aa.ne' p)) qq)))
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
private lemma z_1_1_1_1_11_61 : safe 51952745 51609600 1 61 48 :=
  scan_sound 51952745 51609600 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_157 : safe 51952745 51609600 1 157 48 :=
  scan_sound 51952745 51609600 1 157 [(1235901217,25),(3,0),(7,0),(287271583,23),(3,0),(104609147,22),(13,0),(3,0),(1048211153,21),(5,0),(3,0),(1211671631,19),(65,0),(3,0),(5,0),(11,0),(3,0),(1944870659,17),(1662764413,17),(3,0),(684101657,16),(467468251,15),(3,0),(7,0),(5,0),(3,0),(11,0),(1979875759,14),(3,0),(5,0),(7,0),(3,0),(13,0),(340136803,12),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1176979091,11),(562972429,10),(3,0),(5,0),(13,0),(3,0),(2532550439,10)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_253 : safe 51952745 51609600 1 253 25 :=
  scan_sound 51952745 51609600 1 253 [(11,0),(3,0),(2191238717,10),(7,0),(3,0),(2672729243,9),(5,0),(3,0),(702676721,8),(1108082419,8),(3,0),(5,0),(1734398857,8),(3,0),(1009435589,8),(1790560903,8),(3,0),(7,0),(17,0),(3,0),(920746553,7),(5,0),(3,0),(13,0),(7,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 51952745 51609600 1 := block (n:=121) (join z_1_1_1_1_11_61 (join z_1_1_1_1_11_157 z_1_1_1_1_11_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_61 : safe 51952745 51609600 2 61 48 :=
  scan_sound 51952745 51609600 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_157 : safe 51952745 51609600 2 157 48 :=
  scan_sound 51952745 51609600 2 157 [(12991992661,0),(3,0),(7,0),(95,0),(3,0),(270830439181,0),(13,0),(3,0),(223136077621,0),(5,0),(3,0),(2426250229,0),(103542199909,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(322368862141,0),(3,0),(95,0),(356816755789,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(77430598141,0),(3,0),(106263092821,0),(110536104709,0),(3,0),(27512051821,0),(5,0),(3,0),(95,0),(445554223069,0),(3,0),(5,0),(13,0),(3,0),(21471253189,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_253 : safe 51952745 51609600 2 253 25 :=
  scan_sound 51952745 51609600 2 253 [(11,0),(3,0),(554994428221,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(232918784989,0),(3,0),(5,0),(95,0),(3,0),(734636347789,0),(346769989381,0),(3,0),(7,0),(17,0),(3,0),(832788576901,0),(5,0),(3,0),(13,0),(7,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 51952745 51609600 2 := block (n:=121) (join z_1_1_1_1_12_61 (join z_1_1_1_1_12_157 z_1_1_1_1_12_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_61 : safe 51952745 51609600 3 61 48 :=
  scan_sound 51952745 51609600 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_157 : safe 51952745 51609600 3 157 48 :=
  scan_sound 51952745 51609600 3 157 [(20681590330393,0),(3,0),(7,0),(41436015248167,0),(3,0),(48041732634923,0),(13,0),(3,0),(10337442896297,0),(5,0),(3,0),(53288042974391,0),(65,0),(3,0),(5,0),(11,0),(3,0),(41176652575619,0),(6585917340157,0),(3,0),(5971369462913,0),(68686035160651,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65171671219159,0),(3,0),(5,0),(7,0),(3,0),(13,0),(35983705334947,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(35538524738989,0),(3,0),(5,0),(13,0),(3,0),(122097656573759,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_253 : safe 51952745 51609600 3 253 25 :=
  scan_sound 51952745 51609600 3 253 [(11,0),(3,0),(33878288837693,0),(7,0),(3,0),(43146049251467,0),(5,0),(3,0),(99195381085961,0),(154257871502419,0),(3,0),(5,0),(88710978268753,0),(3,0),(65,0),(91598731346527,0),(3,0),(7,0),(17,0),(3,0),(50228319487457,0),(5,0),(3,0),(13,0),(7,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 51952745 51609600 3 := block (n:=121) (join z_1_1_1_1_13_61 (join z_1_1_1_1_13_157 z_1_1_1_1_13_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_61 : safe 51952745 51609600 4 61 48 :=
  scan_sound 51952745 51609600 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_157 : safe 51952745 51609600 4 157 48 :=
  scan_sound 51952745 51609600 4 157 [(155,0),(3,0),(7,0),(155,0),(3,0),(635410467876829,0),(13,0),(3,0),(8334136964321389,0),(5,0),(3,0),(4373713065655789,0),(2267780993547469,0),(3,0),(5,0),(11,0),(3,0),(10664960899496509,0),(10327322680839229,0),(3,0),(13922791230251149,0),(10193819163920989,0),(3,0),(7,0),(5,0),(3,0),(11,0),(16702150090298989,0),(3,0),(5,0),(7,0),(3,0),(13,0),(10802790087639229,0),(3,0),(27024846408636589,0),(11725786150327309,0),(3,0),(155,0),(5,0),(3,0),(5038274737203709,0),(32661246716125309,0),(3,0),(5,0),(13,0),(3,0),(26775176899518349,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_253 : safe 51952745 51609600 4 253 25 :=
  scan_sound 51952745 51609600 4 253 [(11,0),(3,0),(31461027233296189,0),(7,0),(3,0),(3667464294920029,0),(5,0),(3,0),(20363842635331309,0),(13392423561365629,0),(3,0),(5,0),(47444399609868109,0),(3,0),(155,0),(155,0),(3,0),(7,0),(17,0),(3,0),(69991462880176909,0),(5,0),(3,0),(13,0),(7,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 51952745 51609600 4 := block (n:=121) (join z_1_1_1_1_14_61 (join z_1_1_1_1_14_157 z_1_1_1_1_14_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_61 : safe 51952745 51609600 5 61 38 :=
  scan_sound 51952745 51609600 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 51952745 51609600 5 := block (n:=38) z_1_1_1_1_15_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_61 : safe 51952745 51609600 6 61 4 :=
  scan_sound 51952745 51609600 6 61 [(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 51952745 51609600 6 := block (n:=4) z_1_1_1_1_16_61 (by decide)
private lemma row_1_1_1_1_1 : certified 51952745 51609600 [] := by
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
private lemma z_1_1_1_1_21_61 : safe 3065211955 3045826560 1 61 48 :=
  scan_sound 3065211955 3045826560 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_157 : safe 3065211955 3045826560 1 157 48 :=
  scan_sound 3065211955 3045826560 1 157 [(0,0),(3,0),(7,0),(20534549741,0),(3,0),(16774368193,0),(13,0),(3,0),(17143318627,0),(5,0),(3,0),(36885536509,0),(65,0),(3,0),(5,0),(11,0),(3,0),(95803586521,0),(62862765479,0),(3,0),(100640972731,0),(67463128289,0),(3,0),(7,0),(5,0),(3,0),(11,0),(29732520221,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1547824889,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(74727556489,0),(35388762455,0),(3,0),(5,0),(13,0),(3,0),(83532386821,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_253 : safe 3065211955 3045826560 1 253 32 :=
  scan_sound 3065211955 3045826560 1 253 [(11,0),(3,0),(64800539623,0),(7,0),(3,0),(48785616673,0),(5,0),(3,0),(7016994499,0),(46698072233,0),(3,0),(5,0),(5200159499,0),(3,0),(135760661503,0),(16373458469,0),(3,0),(7,0),(17,0),(3,0),(77758225435,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(165245753213,0),(3,0),(65,0),(109164408095,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 3065211955 3045826560 1 := block (n:=128) (join z_1_1_1_1_21_61 (join z_1_1_1_1_21_157 z_1_1_1_1_21_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_61 : safe 3065211955 3045826560 2 61 48 :=
  scan_sound 3065211955 3045826560 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_157 : safe 3065211955 3045826560 2 157 48 :=
  scan_sound 3065211955 3045826560 2 157 [(0,0),(3,0),(7,0),(95,0),(3,0),(12498957964631,0),(13,0),(3,0),(16841072746319,0),(5,0),(3,0),(5582824995215,0),(9629644560863,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(5774114480231,0),(3,0),(95,0),(10641018279191,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(20805482713895,0),(3,0),(7641464054447,0),(7861377293759,0),(3,0),(12745253914487,0),(5,0),(3,0),(95,0),(34010650005191,0),(3,0),(5,0),(13,0),(3,0),(32607728765183,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_253 : safe 3065211955 3045826560 2 253 32 :=
  scan_sound 3065211955 3045826560 2 253 [(11,0),(3,0),(27859512753383,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(37393753524935,0),(3,0),(5,0),(95,0),(3,0),(19402710491351,0),(18667976198591,0),(3,0),(7,0),(17,0),(3,0),(32454682551359,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(10886409692303,0),(3,0),(95,0),(57177967302935,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 3065211955 3045826560 2 := block (n:=128) (join z_1_1_1_1_22_61 (join z_1_1_1_1_22_157 z_1_1_1_1_22_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_61 : safe 3065211955 3045826560 3 61 48 :=
  scan_sound 3065211955 3045826560 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_157 : safe 3065211955 3045826560 3 157 48 :=
  scan_sound 3065211955 3045826560 3 157 [(0,0),(3,0),(7,0),(2499663160124933,0),(3,0),(2224294902057937,0),(13,0),(3,0),(2591379593229163,0),(5,0),(3,0),(566947663788469,0),(65,0),(3,0),(5,0),(11,0),(3,0),(2569116527930713,0),(1371307224253223,0),(3,0),(1647105605187187,0),(4381224455952689,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1004776140731669,0),(3,0),(5,0),(7,0),(3,0),(13,0),(463912810188473,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(3969081352850231,0),(3,0),(5,0),(13,0),(3,0),(2480531990544589,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_253 : safe 3065211955 3045826560 3 253 32 :=
  scan_sound 3065211955 3045826560 3 253 [(11,0),(3,0),(74360588989927,0),(7,0),(3,0),(2978618320258033,0),(5,0),(3,0),(486023860327819,0),(9089085111012041,0),(3,0),(5,0),(7522637412503267,0),(3,0),(65,0),(11134731464173613,0),(3,0),(7,0),(17,0),(3,0),(7360881568869523,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(11646196961279183,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 3065211955 3045826560 3 := block (n:=128) (join z_1_1_1_1_23_61 (join z_1_1_1_1_23_157 z_1_1_1_1_23_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_61 : safe 3065211955 3045826560 4 61 48 :=
  scan_sound 3065211955 3045826560 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_157 : safe 3065211955 3045826560 4 157 3 :=
  scan_sound 3065211955 3045826560 4 157 [(0,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 3065211955 3045826560 4 := block (n:=51) (join z_1_1_1_1_24_61 z_1_1_1_1_24_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_61 : safe 3065211955 3045826560 5 61 5 :=
  scan_sound 3065211955 3045826560 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 3065211955 3045826560 5 := block (n:=5) z_1_1_1_1_25_61 (by decide)
private lemma b_1_1_1_1_26 : barrier 3065211955 3045826560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 3065211955 3045826560 [] := by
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_31_61 : safe 180847505345 179704627200 1 61 48 :=
  scan_sound 180847505345 179704627200 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_31_157 : safe 180847505345 179704627200 1 157 48 :=
  scan_sound 180847505345 179704627200 1 157 [(0,0),(3,0),(7,0),(1720529857783,0),(3,0),(2667587403827,0),(13,0),(3,0),(1663873973753,0),(5,0),(3,0),(4558470144551,0),(65,0),(3,0),(5,0),(11,0),(3,0),(5001430276859,0),(6628210802053,0),(3,0),(4050009794177,0),(571258657171,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4392454833799,0),(3,0),(5,0),(7,0),(3,0),(13,0),(5851598679643,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(2105774496011,0),(8481309943189,0),(3,0),(5,0),(13,0),(3,0),(6694316855999,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_31_253 : safe 180847505345 179704627200 1 253 32 :=
  scan_sound 180847505345 179704627200 1 253 [(11,0),(3,0),(7937627675717,0),(7,0),(3,0),(3989713474643,0),(5,0),(3,0),(4007343874841,0),(7811379679339,0),(3,0),(5,0),(9147806468977,0),(3,0),(1177094884109,0),(4127870053663,0),(3,0),(7,0),(17,0),(3,0),(3509083207073,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(208736142247,0),(3,0),(65,0),(10713953270893,0),(3,0)] (by decide)
private lemma b_1_1_1_1_31 : barrier 180847505345 179704627200 1 := block (n:=128) (join z_1_1_1_1_31_61 (join z_1_1_1_1_31_157 z_1_1_1_1_31_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_32_61 : safe 180847505345 179704627200 2 61 48 :=
  scan_sound 180847505345 179704627200 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_32_157 : safe 180847505345 179704627200 2 157 48 :=
  scan_sound 180847505345 179704627200 2 157 [(0,0),(3,0),(7,0),(95,0),(3,0),(158920920058261,0),(13,0),(3,0),(225168712597501,0),(5,0),(3,0),(390768581716669,0),(991558628988589,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(312662479219141,0),(3,0),(95,0),(1377190863809749,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(286416750204421,0),(3,0),(1820118236214301,0),(561628874581069,0),(3,0),(1111530436419061,0),(5,0),(3,0),(95,0),(1445965764718309,0),(3,0),(5,0),(13,0),(3,0),(1376049057133069,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_32_253 : safe 180847505345 179704627200 2 253 32 :=
  scan_sound 180847505345 179704627200 2 253 [(11,0),(3,0),(2380739746469701,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(1472115152601829,0),(3,0),(5,0),(95,0),(3,0),(1034754815792149,0),(207621944428621,0),(3,0),(7,0),(17,0),(3,0),(764815488643021,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1189563830279101,0),(3,0),(95,0),(3167065789216981,0),(3,0)] (by decide)
private lemma b_1_1_1_1_32 : barrier 180847505345 179704627200 2 := block (n:=128) (join z_1_1_1_1_32_61 (join z_1_1_1_1_32_157 z_1_1_1_1_32_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_33_61 : safe 180847505345 179704627200 3 61 48 :=
  scan_sound 180847505345 179704627200 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_33_157 : safe 180847505345 179704627200 3 157 26 :=
  scan_sound 180847505345 179704627200 3 157 [(0,0),(3,0),(7,0),(17885536957615807,0),(3,0),(87865506069565283,0),(13,0),(3,0),(151208565296584337,0),(5,0),(3,0),(12803990332604111,0),(65,0),(3,0),(5,0),(11,0),(3,0),(200178164112663419,0),(29693639579182597,0),(3,0),(483813740197673,0),(129180033750237571,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_33 : barrier 180847505345 179704627200 3 := block (n:=74) (join z_1_1_1_1_33_61 z_1_1_1_1_33_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_34_61 : safe 180847505345 179704627200 4 61 6 :=
  scan_sound 180847505345 179704627200 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_1_1_34 : barrier 180847505345 179704627200 4 := block (n:=6) z_1_1_1_1_34_61 (by decide)
private lemma b_1_1_1_1_35 : barrier 180847505345 179704627200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_36 : barrier 180847505345 179704627200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_3 : certified 180847505345 179704627200 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_1_31
  · exact b_1_1_1_1_32
  · exact b_1_1_1_1_33
  · exact b_1_1_1_1_34
  · exact b_1_1_1_1_35
  · exact b_1_1_1_1_36

private lemma row_1_1_1_1 : certified 880555 860160 [59] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase row_1_1_1_1_3 (takeCase (fun _ => quick 1659989724287 (by decide)) (takeCase (fun _ => quick 112883169707149 (by decide)) (takeCase (fun _ => quick 6443541437868503 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_61 : safe 1610535095 1601510400 1 61 48 :=
  scan_sound 1610535095 1601510400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_157 : safe 1610535095 1601510400 1 157 48 :=
  scan_sound 1610535095 1601510400 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(20148725201,0),(65,0),(3,0),(5,0),(11,0),(3,0),(54884119709,0),(60379537123,0),(3,0),(53427140807,0),(24594151621,0),(3,0),(7,0),(5,0),(3,0),(11,0),(40877321329,0),(3,0),(5,0),(7,0),(3,0),(13,0),(34368648253,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(37364194061,0),(73555264339,0),(3,0),(5,0),(13,0),(3,0),(58011764729,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_253 : safe 1610535095 1601510400 1 253 48 :=
  scan_sound 1610535095 1601510400 1 253 [(11,0),(3,0),(20771108387,0),(7,0),(3,0),(76833604613,0),(5,0),(3,0),(69347262191,0),(35769898669,0),(3,0),(5,0),(19662227287,0),(3,0),(69955870619,0),(80154818713,0),(3,0),(7,0),(17,0),(3,0),(41707117223,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(22394085457,0),(3,0),(65,0),(28829299003,0),(3,0),(59768230367,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(38849839577,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_349 : safe 1610535095 1601510400 1 349 4 :=
  scan_sound 1610535095 1601510400 1 349 [(37289094271,0),(3,0),(295,0),(5,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 1610535095 1601510400 1 := block (n:=148) (join (join z_1_1_1_2_11_61 z_1_1_1_2_11_157) (join z_1_1_1_2_11_253 z_1_1_1_2_11_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_61 : safe 1610535095 1601510400 2 61 48 :=
  scan_sound 1610535095 1601510400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_157 : safe 1610535095 1601510400 2 157 48 :=
  scan_sound 1610535095 1601510400 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(5297595821419,0),(10199248729339,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(7675787931811,0),(3,0),(95,0),(10431581698579,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(722377856611,0),(3,0),(3926152712971,0),(11118024757339,0),(3,0),(14710376236531,0),(5,0),(3,0),(95,0),(17511973495939,0),(3,0),(5,0),(13,0),(3,0),(17039736464539,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_253 : safe 1610535095 1601510400 2 253 48 :=
  scan_sound 1610535095 1601510400 2 253 [(11,0),(3,0),(13793145848611,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(18338709644419,0),(3,0),(5,0),(95,0),(3,0),(22262263692499,0),(3868174187611,0),(3,0),(7,0),(17,0),(3,0),(6335247419611,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(25394238454891,0),(3,0),(95,0),(19403253269011,0),(3,0),(11682482442571,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(24118802241091,0),(3,0),(11,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_349 : safe 1610535095 1601510400 2 349 4 :=
  scan_sound 1610535095 1601510400 2 349 [(95,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 1610535095 1601510400 2 := block (n:=148) (join (join z_1_1_1_2_12_61 z_1_1_1_2_12_157) (join z_1_1_1_2_12_253 z_1_1_1_2_12_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_61 : safe 1610535095 1601510400 3 61 48 :=
  scan_sound 1610535095 1601510400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_157 : safe 1610535095 1601510400 3 157 48 :=
  scan_sound 1610535095 1601510400 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(1510670554873961,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1583554228654109,0),(978396859867747,0),(3,0),(83667955523423,0),(1558338690088021,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1233567800069449,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2932718604778237,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(1822000286474419,0),(3,0),(5,0),(13,0),(3,0),(1040057886239969,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_253 : safe 1610535095 1601510400 3 253 48 :=
  scan_sound 1610535095 1601510400 3 253 [(11,0),(3,0),(4099335452141603,0),(7,0),(3,0),(4789388323559957,0),(5,0),(3,0),(5201410451203031,0),(2125313409658189,0),(3,0),(5,0),(5498833878475663,0),(3,0),(65,0),(6942628323489217,0),(3,0),(7,0),(17,0),(3,0),(7765872581442047,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(6581801445396907,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(9812509172275073,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_349 : safe 1610535095 1601510400 3 349 4 :=
  scan_sound 1610535095 1601510400 3 349 [(2876698405630471,0),(3,0),(295,0),(5,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 1610535095 1601510400 3 := block (n:=148) (join (join z_1_1_1_2_13_61 z_1_1_1_2_13_157) (join z_1_1_1_2_13_253 z_1_1_1_2_13_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_61 : safe 1610535095 1601510400 4 61 48 :=
  scan_sound 1610535095 1601510400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_157 : safe 1610535095 1601510400 4 157 14 :=
  scan_sound 1610535095 1601510400 4 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(50586544127422579,0),(195212114621086099,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 1610535095 1601510400 4 := block (n:=62) (join z_1_1_1_2_14_61 z_1_1_1_2_14_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_61 : safe 1610535095 1601510400 5 61 8 :=
  scan_sound 1610535095 1601510400 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 1610535095 1601510400 5 := block (n:=8) z_1_1_1_2_15_61 (by decide)
private lemma b_1_1_1_2_16 : barrier 1610535095 1601510400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 1610535095 1601510400 [] := by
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

private lemma row_1_1_1_2 : certified 27297205 26691840 [59] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 13997184569 (by decide)) (takeCase (fun _ => quick 108815483419 (by decide)) (takeCase (fun _ => quick 43851156103841 (by decide)) (takeCase (fun _ => quick 2192820660043219 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [59] := branch (takeCase (fun _ => quick 226333997539 (by decide)) (takeCase (fun _ => quick 1832760213881 (by decide)) (takeCase (fun _ => quick 939857244237019 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [59] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [59] := branch (takeCase (fun _ => quick 139583175123619 (by decide)) (takeCase (fun _ => quick 3064976756154041 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_7 : certified 781495803822955 764190369546240 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 59] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase row_1_1_1_7 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_61 : safe 1194913135 1189171200 1 61 48 :=
  scan_sound 1194913135 1189171200 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_157 : safe 1194913135 1189171200 1 157 48 :=
  scan_sound 1194913135 1189171200 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(42320835113,0),(3,0),(5,0),(7,0),(3,0),(13,0),(19847834261,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(26623385317,0),(8133616763,0),(3,0),(5,0),(13,0),(3,0),(55732693873,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_253 : safe 1194913135 1189171200 1 253 48 :=
  scan_sound 1194913135 1189171200 1 253 [(11,0),(3,0),(48440339659,0),(7,0),(3,0),(3315103261,0),(5,0),(3,0),(22911555127,0),(13846939013,0),(3,0),(5,0),(51866651999,0),(3,0),(9161173123,0),(56624619281,0),(3,0),(7,0),(17,0),(3,0),(6048848431,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(35631660809,0),(3,0),(65,0),(19666211,0),(3,0),(44552191399,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(16685675393,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(21199380049,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_349 : safe 1194913135 1189171200 1 349 34 :=
  scan_sound 1194913135 1189171200 1 349 [(4582146887,0),(3,0),(295,0),(5,0),(3,0),(82992808957,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(71564438591,0),(3,0),(13,0),(95,0),(3,0),(55332714421,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(36284927159,0),(3,0),(52916565403,0),(13,0),(3,0),(11,0),(23646120707,0),(3,0),(7,0),(5,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1194913135 1189171200 1 := block (n:=178) (join (join z_1_1_2_1_11_61 z_1_1_2_1_11_157) (join z_1_1_2_1_11_253 z_1_1_2_1_11_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_61 : safe 1194913135 1189171200 2 61 48 :=
  scan_sound 1194913135 1189171200 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_157 : safe 1194913135 1189171200 2 157 48 :=
  scan_sound 1194913135 1189171200 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(10867623841547,0),(3,0),(2714490637427,0),(6498264138563,0),(3,0),(3689865443867,0),(5,0),(3,0),(95,0),(13730261662763,0),(3,0),(5,0),(13,0),(3,0),(7855749595523,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_253 : safe 1194913135 1189171200 2 253 48 :=
  scan_sound 1194913135 1189171200 2 253 [(11,0),(3,0),(11613318853067,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(13252117903403,0),(3,0),(5,0),(95,0),(3,0),(13956182199803,0),(5466114154307,0),(3,0),(7,0),(17,0),(3,0),(4604434710467,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(18005716666067,0),(3,0),(95,0),(1324362171707,0),(3,0),(8872290275507,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(17880190020323,0),(3,0),(5,0),(4775847554027,0),(3,0),(11,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_349 : safe 1194913135 1189171200 2 349 34 :=
  scan_sound 1194913135 1189171200 2 349 [(95,0),(3,0),(95,0),(5,0),(3,0),(1298115812603,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(5465150318723,0),(3,0),(23009688766667,0),(5,0),(3,0),(28641909100163,0),(17,0),(3,0),(5,0),(155,0),(3,0),(31336381410923,0),(13,0),(3,0),(11,0),(5182963088123,0),(3,0),(7,0),(5,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1194913135 1189171200 2 := block (n:=178) (join (join z_1_1_2_1_12_61 z_1_1_2_1_12_157) (join z_1_1_2_1_12_253 z_1_1_2_1_12_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_61 : safe 1194913135 1189171200 3 61 48 :=
  scan_sound 1194913135 1189171200 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_157 : safe 1194913135 1189171200 3 157 48 :=
  scan_sound 1194913135 1189171200 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1624291363650113,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2091015162997589,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(758764319051483,0),(3,0),(5,0),(13,0),(3,0),(2399026386524953,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_253 : safe 1194913135 1189171200 3 253 48 :=
  scan_sound 1194913135 1189171200 3 253 [(11,0),(3,0),(3809977910425291,0),(7,0),(3,0),(4264011800973229,0),(5,0),(3,0),(1136862963504607,0),(1120970772180773,0),(3,0),(5,0),(890545074314711,0),(3,0),(65,0),(5079777607808249,0),(3,0),(7,0),(17,0),(3,0),(4302721468738759,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(5791035933314579,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(8232355507312073,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(7498243320068281,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_349 : safe 1194913135 1189171200 3 349 34 :=
  scan_sound 1194913135 1189171200 3 349 [(7611571214790287,0),(3,0),(295,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(11695991459070839,0),(3,0),(13,0),(95,0),(3,0),(7026140712212149,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(2399700221128031,0),(3,0),(8004341051707963,0),(13,0),(3,0),(11,0),(8578890294490547,0),(3,0),(7,0),(5,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1194913135 1189171200 3 := block (n:=178) (join (join z_1_1_2_1_13_61 z_1_1_2_1_13_157) (join z_1_1_2_1_13_253 z_1_1_2_1_13_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_61 : safe 1194913135 1189171200 4 61 48 :=
  scan_sound 1194913135 1189171200 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_157 : safe 1194913135 1189171200 4 157 19 :=
  scan_sound 1194913135 1189171200 4 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1194913135 1189171200 4 := block (n:=67) (join z_1_1_2_1_14_61 z_1_1_2_1_14_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_61 : safe 1194913135 1189171200 5 61 10 :=
  scan_sound 1194913135 1189171200 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1194913135 1189171200 5 := block (n:=10) z_1_1_2_1_15_61 (by decide)
private lemma b_1_1_2_1_16 : barrier 1194913135 1189171200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1194913135 1189171200 [] := by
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

private lemma row_1_1_2_1 : certified 20252765 19819520 [59] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 422518193 (by decide)) (takeCase (fun _ => quick 381061687043 (by decide)) (takeCase (fun _ => quick 12015435113433 (by decide)) (takeCase (fun _ => quick 1325592993526523 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_61 : safe 37042307185 36901468800 1 61 48 :=
  scan_sound 37042307185 36901468800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_157 : safe 37042307185 36901468800 1 157 48 :=
  scan_sound 37042307185 36901468800 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_253 : safe 37042307185 36901468800 1 253 48 :=
  scan_sound 37042307185 36901468800 1 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(475006293571,0),(5,0),(3,0),(1824141315817,0),(1438123967963,0),(3,0),(5,0),(1112614115009,0),(3,0),(1563441883933,0),(1213890305231,0),(3,0),(7,0),(17,0),(3,0),(477604685041,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1867696499159,0),(3,0),(65,0),(1626849171581,0),(3,0),(162763584889,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(1082820052879,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_349 : safe 37042307185 36901468800 1 349 48 :=
  scan_sound 37042307185 36901468800 1 349 [(652321903577,0),(3,0),(295,0),(5,0),(3,0),(700759042147,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(165592764641,0),(3,0),(13,0),(95,0),(3,0),(830736989611,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(2713142054249,0),(3,0),(721668631813,0),(13,0),(3,0),(11,0),(2326995024797,0),(3,0),(7,0),(5,0),(3,0),(1431091049767,0),(377167322993,0),(3,0),(5,0),(7,0),(3,0),(524515547323,0),(155,0),(3,0),(19,0),(2866160740307,0),(3,0),(737213999791,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_445 : safe 37042307185 36901468800 1 445 41 :=
  scan_sound 37042307185 36901468800 1 445 [(5,0),(3,0),(1683118848277,0),(11,0),(3,0),(5,0),(1198143976109,0),(3,0),(1867535424553,0),(2457192410651,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(3032346339787,0),(13,0),(3,0),(5,0),(2258749623779,0),(3,0),(2831974397503,0),(17,0),(3,0),(7,0),(3642035311127,0),(3,0),(1036807397011,0),(5,0),(3,0),(2947144973497,0),(7,0),(3,0),(5,0),(11,0),(3,0),(2249375526253,0),(2929356526751,0),(3,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 37042307185 36901468800 1 := block (n:=233) (join (join z_1_1_2_2_11_61 z_1_1_2_2_11_157) (join z_1_1_2_2_11_253 (join z_1_1_2_2_11_349 z_1_1_2_2_11_445))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_61 : safe 37042307185 36901468800 2 61 48 :=
  scan_sound 37042307185 36901468800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_157 : safe 37042307185 36901468800 2 157 48 :=
  scan_sound 37042307185 36901468800 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_253 : safe 37042307185 36901468800 2 253 48 :=
  scan_sound 37042307185 36901468800 2 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(65,0),(237243787537013,0),(3,0),(5,0),(95,0),(3,0),(208067863920293,0),(165682991414237,0),(3,0),(7,0),(17,0),(3,0),(83400687559517,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(162469115281997,0),(3,0),(95,0),(272531858478437,0),(3,0),(469980832958957,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(736690208187317,0),(3,0),(11,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_349 : safe 37042307185 36901468800 2 349 48 :=
  scan_sound 37042307185 36901468800 2 349 [(95,0),(3,0),(95,0),(5,0),(3,0),(61796617121573,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(854329072470173,0),(3,0),(555575402409557,0),(5,0),(3,0),(863001704916893,0),(17,0),(3,0),(5,0),(155,0),(3,0),(399054669774773,0),(13,0),(3,0),(11,0),(6375174053,0),(3,0),(7,0),(5,0),(3,0),(65,0),(533768879185373,0),(3,0),(5,0),(7,0),(3,0),(1162025267362613,0),(847907112544757,0),(3,0),(19,0),(4805,0),(3,0),(535980871150877,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_445 : safe 37042307185 36901468800 2 445 41 :=
  scan_sound 37042307185 36901468800 2 445 [(5,0),(3,0),(226106904903893,0),(11,0),(3,0),(5,0),(920177889997637,0),(3,0),(89238350420813,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(277025471965973,0),(13,0),(3,0),(5,0),(133881136178597,0),(3,0),(308846245198973,0),(17,0),(3,0),(7,0),(1652788944781133,0),(3,0),(65,0),(5,0),(3,0),(1454929106191853,0),(7,0),(3,0),(5,0),(11,0),(3,0),(4805,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 37042307185 36901468800 2 := block (n:=233) (join (join z_1_1_2_2_12_61 z_1_1_2_2_12_157) (join z_1_1_2_2_12_253 (join z_1_1_2_2_12_349 z_1_1_2_2_12_445))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_61 : safe 37042307185 36901468800 3 61 48 :=
  scan_sound 37042307185 36901468800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_157 : safe 37042307185 36901468800 3 157 48 :=
  scan_sound 37042307185 36901468800 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_253 : safe 37042307185 36901468800 3 253 28 :=
  scan_sound 37042307185 36901468800 3 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(15995801280223297,0),(78021061914814523,0),(3,0),(5,0),(123703999828580681,0),(3,0),(65,0),(102364147304623079,0),(3,0),(7,0),(17,0),(3,0),(127373915249984089,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 37042307185 36901468800 3 := block (n:=124) (join z_1_1_2_2_13_61 (join z_1_1_2_2_13_157 z_1_1_2_2_13_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_61 : safe 37042307185 36901468800 4 61 19 :=
  scan_sound 37042307185 36901468800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 37042307185 36901468800 4 := block (n:=19) z_1_1_2_2_14_61 (by decide)
private lemma b_1_1_2_2_15 : barrier 37042307185 36901468800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 37042307185 36901468800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 37042307185 36901468800 [] := by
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

private lemma row_1_1_2_2 : certified 627835715 615024480 [59] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 296655362383 (by decide)) (takeCase (fun _ => quick 25169513533853 (by decide)) (takeCase (fun _ => quick 263208157360135 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [59] := branch (takeCase (fun _ => quick 5628682230293 (by decide)) (takeCase (fun _ => quick 367326963574607 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [59] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_6 : certified 579819467352515 568007089172320 [59] := branch (takeCase (fun _ => quick 6604579366584533 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 59] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_61 : safe 27483002105 27353088000 1 61 48 :=
  scan_sound 27483002105 27353088000 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_157 : safe 27483002105 27353088000 1 157 48 :=
  scan_sound 27483002105 27353088000 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(763056654271,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1027368618547,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(260915386979,0),(351001524541,0),(3,0),(5,0),(13,0),(3,0),(284795887031,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_253 : safe 27483002105 27353088000 1 253 48 :=
  scan_sound 27483002105 27353088000 1 253 [(11,0),(3,0),(921849197933,0),(7,0),(3,0),(543127390187,0),(5,0),(3,0),(1012142657249,0),(975563631811,0),(3,0),(5,0),(1318494978553,0),(3,0),(578889757301,0),(819140029207,0),(3,0),(7,0),(17,0),(3,0),(945032482217,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1279141858783,0),(3,0),(65,0),(342968487637,0),(3,0),(641440356593,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1610755674151,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(208842878423,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_349 : safe 27483002105 27353088000 1 349 37 :=
  scan_sound 27483002105 27353088000 1 349 [(388725081169,0),(3,0),(295,0),(5,0),(3,0),(1684140373259,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(820487849497,0),(3,0),(13,0),(95,0),(3,0),(946471909907,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(698046053473,0),(3,0),(1910962513181,0),(13,0),(3,0),(11,0),(210917790709,0),(3,0),(7,0),(5,0),(3,0),(1402238823599,0),(28130865961,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 27483002105 27353088000 1 := block (n:=181) (join (join z_1_1_3_1_11_61 z_1_1_3_1_11_157) (join z_1_1_3_1_11_253 z_1_1_3_1_11_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_61 : safe 27483002105 27353088000 2 61 48 :=
  scan_sound 27483002105 27353088000 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_157 : safe 27483002105 27353088000 2 157 48 :=
  scan_sound 27483002105 27353088000 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(33440776486189,0),(3,0),(75367253955589,0),(118274765641141,0),(3,0),(290941347075229,0),(5,0),(3,0),(95,0),(166850776005901,0),(3,0),(5,0),(13,0),(3,0),(343726293700981,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_253 : safe 27483002105 27353088000 2 253 48 :=
  scan_sound 27483002105 27353088000 2 253 [(11,0),(3,0),(235868243036269,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(27414401872141,0),(3,0),(5,0),(95,0),(3,0),(149668929625021,0),(566793378229,0),(3,0),(7,0),(17,0),(3,0),(58234066140469,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(153102269077669,0),(3,0),(95,0),(295711048001149,0),(3,0),(408660488882629,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(402889144057621,0),(3,0),(5,0),(131360046486349,0),(3,0),(11,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_349 : safe 27483002105 27353088000 2 349 37 :=
  scan_sound 27483002105 27353088000 2 349 [(95,0),(3,0),(95,0),(5,0),(3,0),(631572498445501,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(550240090407541,0),(3,0),(88001011902829,0),(5,0),(3,0),(736412874579061,0),(17,0),(3,0),(5,0),(155,0),(3,0),(407956864459981,0),(13,0),(3,0),(11,0),(735274808039101,0),(3,0),(7,0),(5,0),(3,0),(65,0),(85063674457141,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 27483002105 27353088000 2 := block (n:=181) (join (join z_1_1_3_1_12_61 z_1_1_3_1_12_157) (join z_1_1_3_1_12_253 z_1_1_3_1_12_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_61 : safe 27483002105 27353088000 3 61 48 :=
  scan_sound 27483002105 27353088000 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_157 : safe 27483002105 27353088000 3 157 48 :=
  scan_sound 27483002105 27353088000 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(42738744952489843,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(10819880340880861,0),(3,0),(5,0),(13,0),(3,0),(8483059961777231,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_253 : safe 27483002105 27353088000 3 253 40 :=
  scan_sound 27483002105 27353088000 3 253 [(11,0),(3,0),(72037798680894317,0),(7,0),(3,0),(31802777669756123,0),(5,0),(3,0),(26320207563206009,0),(40967212984103971,0),(3,0),(5,0),(40040197985134657,0),(3,0),(65,0),(71534632038583663,0),(3,0),(7,0),(17,0),(3,0),(54077833033742033,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(44422238623023973,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(141344886919292191,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 27483002105 27353088000 3 := block (n:=136) (join z_1_1_3_1_13_61 (join z_1_1_3_1_13_157 z_1_1_3_1_13_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_61 : safe 27483002105 27353088000 4 61 22 :=
  scan_sound 27483002105 27353088000 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 27483002105 27353088000 4 := block (n:=22) z_1_1_3_1_14_61 (by decide)
private lemma b_1_1_3_1_15 : barrier 27483002105 27353088000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 27483002105 27353088000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 27483002105 27353088000 [] := by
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

private lemma row_1_1_3_1 : certified 465813595 455884800 [59] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 198005925239 (by decide)) (takeCase (fun _ => quick 15586606528501 (by decide)) (takeCase (fun _ => quick 862607703250319 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [59] := branch (takeCase (fun _ => quick 131638744051 (by decide)) (takeCase (fun _ => quick 9705459662249 (by decide)) (takeCase (fun _ => quick 546712471979371 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [59] := branch (takeCase (fun _ => quick 90674839719091 (by decide)) (takeCase (fun _ => quick 3462052802524649 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_5 : certified 430188637067995 421457747558400 [59] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 59] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [59] := branch (takeCase (fun _ => quick 100831232027 (by decide)) (takeCase (fun _ => quick 586864643489 (by decide)) (takeCase (fun _ => quick 21185557578707 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [59] := branch (takeCase (fun _ => quick 1312995745157 (by decide)) (takeCase (fun _ => quick 114601555554847 (by decide)) (takeCase (fun _ => quick 2874088334025677 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 319172214598835 312695516117600 [59] := branch (takeCase (fun _ => quick 45704497182917 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 59] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 59] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [59] := branch (takeCase (fun _ => quick 46989447488363 (by decide)) (takeCase (fun _ => quick 639821961399953 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [59] := branch (takeCase (fun _ => quick 663504916938293 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 59] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [59] := branch (takeCase (fun _ => quick 1220357815969741 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 59] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [31, 59] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 59] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_61 : safe 987102155 983162880 1 61 48 :=
  scan_sound 987102155 983162880 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_157 : safe 987102155 983162880 1 157 48 :=
  scan_sound 987102155 983162880 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(1105291037,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_253 : safe 987102155 983162880 1 253 48 :=
  scan_sound 987102155 983162880 1 253 [(11,0),(3,0),(30165805679,0),(7,0),(3,0),(37121610329,0),(5,0),(3,0),(5412801899,0),(3154026913,0),(3,0),(5,0),(23613581683,0),(3,0),(15388350407,0),(43255620157,0),(3,0),(7,0),(17,0),(3,0),(11460320771,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(4436655829,0),(3,0),(65,0),(61155178471,1),(3,0),(10771306523,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(18474489325,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(38076960893,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_349 : safe 987102155 983162880 1 349 48 :=
  scan_sound 987102155 983162880 1 349 [(19181477179,0),(3,0),(295,0),(5,0),(3,0),(45611580089,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(41042382547,0),(3,0),(13,0),(95,0),(3,0),(42457694225,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(7093084651,0),(3,0),(18691812095,0),(13,0),(3,0),(11,0),(49347995719,0),(3,0),(7,0),(5,0),(3,0),(50765413829,0),(66192267907,0),(3,0),(5,0),(7,0),(3,0),(57897980993,0),(155,0),(3,0),(19,0),(79313651209,0),(3,0),(21937136093,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_445 : safe 987102155 983162880 1 445 28 :=
  scan_sound 987102155 983162880 1 445 [(5,0),(3,0),(17077208879,0),(11,0),(3,0),(5,0),(36047396215,0),(3,0),(76720356395,0),(19078411873,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(25120897649,0),(13,0),(3,0),(5,0),(45141871417,0),(3,0),(24785674637,0),(17,0),(3,0),(7,0),(8391323029,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 987102155 983162880 1 := block (n:=220) (join (join z_1_2_1_1_11_61 z_1_2_1_1_11_157) (join z_1_2_1_1_11_253 (join z_1_2_1_1_11_349 z_1_2_1_1_11_445))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_61 : safe 987102155 983162880 2 61 48 :=
  scan_sound 987102155 983162880 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_157 : safe 987102155 983162880 2 157 48 :=
  scan_sound 987102155 983162880 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(10550496832711,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_253 : safe 987102155 983162880 2 253 48 :=
  scan_sound 987102155 983162880 2 253 [(11,0),(3,0),(11307658050415,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(8335663428175,0),(3,0),(5,0),(95,0),(3,0),(13853239598047,0),(12831261513607,0),(3,0),(7,0),(17,0),(3,0),(5013773852167,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(15865422090199,0),(3,0),(95,0),(14388602577439,0),(3,0),(8950717203511,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(18008688900775,0),(3,0),(5,0),(18610766830351,0),(3,0),(11,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_349 : safe 987102155 983162880 2 349 48 :=
  scan_sound 987102155 983162880 2 349 [(95,0),(3,0),(95,0),(5,0),(3,0),(24591357955807,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(10896126404551,0),(3,0),(21252201768559,0),(5,0),(3,0),(26274727642567,0),(17,0),(3,0),(5,0),(155,0),(3,0),(8652822420367,0),(13,0),(3,0),(11,0),(2585337111775,0),(3,0),(7,0),(5,0),(3,0),(65,0),(6170239451911,0),(3,0),(5,0),(7,0),(3,0),(21442919027983,0),(3425597548495,0),(3,0),(19,0),(155,0),(3,0),(3114448086343,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_445 : safe 987102155 983162880 2 445 28 :=
  scan_sound 987102155 983162880 2 445 [(5,0),(3,0),(25974113494255,0),(11,0),(3,0),(5,0),(8476449703231,0),(3,0),(25481140010455,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(35846796250543,0),(13,0),(3,0),(5,0),(33498030728671,0),(3,0),(42370169238631,0),(17,0),(3,0),(7,0),(44938929335383,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 987102155 983162880 2 := block (n:=220) (join (join z_1_2_1_1_12_61 z_1_2_1_1_12_157) (join z_1_2_1_1_12_253 (join z_1_2_1_1_12_349 z_1_2_1_1_12_445))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_61 : safe 987102155 983162880 3 61 48 :=
  scan_sound 987102155 983162880 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_157 : safe 987102155 983162880 3 157 48 :=
  scan_sound 987102155 983162880 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(2866493717819813,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_253 : safe 987102155 983162880 3 253 48 :=
  scan_sound 987102155 983162880 3 253 [(11,0),(3,0),(2582345032027247,0),(7,0),(3,0),(693721780040873,0),(5,0),(3,0),(2400281658304499,0),(1336978368993985,0),(3,0),(5,0),(1063253262240907,0),(3,0),(65,0),(1083563426067973,0),(3,0),(7,0),(17,0),(3,0),(3510808010991803,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(2178609387599383,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(3681378116742805,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(277963508190917,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_349 : safe 987102155 983162880 3 349 48 :=
  scan_sound 987102155 983162880 3 349 [(7647266462116579,0),(3,0),(295,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(1083522532970923,0),(3,0),(13,0),(95,0),(3,0),(889961734730513,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(3706584535279987,0),(3,0),(12509698547514143,0),(13,0),(3,0),(11,0),(12281804322526519,0),(3,0),(7,0),(5,0),(3,0),(9197323489451549,0),(65,0),(3,0),(5,0),(7,0),(3,0),(4638235003746977,0),(155,0),(3,0),(19,0),(5201515728015289,0),(3,0),(1903395545799653,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_445 : safe 987102155 983162880 3 445 28 :=
  scan_sound 987102155 983162880 3 445 [(5,0),(3,0),(16072095821116079,0),(11,0),(3,0),(5,0),(15428566312309447,0),(3,0),(14687414738258483,0),(65,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(16427845164428849,0),(13,0),(3,0),(5,0),(15556774406417737,0),(3,0),(52303927172213,0),(17,0),(3,0),(7,0),(65,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 987102155 983162880 3 := block (n:=220) (join (join z_1_2_1_1_13_61 z_1_2_1_1_13_157) (join z_1_2_1_1_13_253 (join z_1_2_1_1_13_349 z_1_2_1_1_13_445))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_61 : safe 987102155 983162880 4 61 48 :=
  scan_sound 987102155 983162880 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_157 : safe 987102155 983162880 4 157 23 :=
  scan_sound 987102155 983162880 4 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 987102155 983162880 4 := block (n:=71) (join z_1_2_1_1_14_61 z_1_2_1_1_14_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_61 : safe 987102155 983162880 5 61 12 :=
  scan_sound 987102155 983162880 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 987102155 983162880 5 := block (n:=12) z_1_2_1_1_15_61 (by decide)
private lemma b_1_2_1_1_16 : barrier 987102155 983162880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 987102155 983162880 [] := by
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

private lemma row_1_2_1_1 : certified 16730545 16386048 [59] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 41803793501 (by decide)) (takeCase (fun _ => quick 450928538695 (by decide)) (takeCase (fun _ => quick 37531194529637 (by decide)) (takeCase (fun _ => quick 1000568675097823 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_61 : safe 30600166805 30508773120 1 61 48 :=
  scan_sound 30600166805 30508773120 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_157 : safe 30600166805 30508773120 1 157 48 :=
  scan_sound 30600166805 30508773120 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_253 : safe 30600166805 30508773120 1 253 48 :=
  scan_sound 30600166805 30508773120 1 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(1745593928675,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_349 : safe 30600166805 30508773120 1 349 48 :=
  scan_sound 30600166805 30508773120 1 349 [(203752894309,0),(3,0),(295,0),(5,0),(3,0),(714771868199,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(1747097333965,0),(3,0),(13,0),(95,0),(3,0),(1323044977103,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(1698039704245,0),(3,0),(2128796975393,0),(13,0),(3,0),(11,0),(32880633049,0),(3,0),(7,0),(5,0),(3,0),(1666171993499,0),(749196702493,0),(3,0),(5,0),(7,0),(3,0),(1653419569055,0),(155,0),(3,0),(19,0),(2174587311319,0),(3,0),(501390482051,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_445 : safe 30600166805 30508773120 1 445 48 :=
  scan_sound 30600166805 30508773120 1 445 [(5,0),(3,0),(2137027245809,0),(11,0),(3,0),(5,0),(2477659329961,0),(3,0),(2346567864437,0),(470507030911,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(975949353839,0),(13,0),(3,0),(5,0),(2884413245863,0),(3,0),(1251244761299,0),(17,0),(3,0),(7,0),(2711600013259,0),(3,0),(1559113372823,0),(5,0),(3,0),(2419890976709,0),(7,0),(3,0),(5,0),(11,0),(3,0),(2713395067241,0),(2609334111667,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_541 : safe 30600166805 30508773120 1 541 48 :=
  scan_sound 30600166805 30508773120 1 541 [(1209523248805,0),(3,0),(5,0),(1851832169755,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(1684019091851,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(1823335258225,0),(3,0),(7,0),(11,0),(3,0),(495146322803,0),(19,0),(3,0),(2235773294177,0),(5,0),(3,0),(2812042875959,0),(3001007250457,0),(3,0),(5,0),(95,0),(3,0),(13,0),(1725273464413,0),(3,0),(1599292489481,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0),(3679599647767,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_637 : safe 30600166805 30508773120 1 637 17 :=
  scan_sound 30600166805 30508773120 1 637 [(7,0),(3,0),(2408298634289,0),(115,0),(3,0),(1160502666503,0),(11,0),(3,0),(80733647285,0),(5,0),(3,0),(3524332596779,0),(1740726149293,0),(3,0),(5,0),(23,0),(3,0)] (by decide)
private lemma b_1_2_1_2_11 : barrier 30600166805 30508773120 1 := block (n:=305) (join (join z_1_2_1_2_11_61 (join z_1_2_1_2_11_157 z_1_2_1_2_11_253)) (join (join z_1_2_1_2_11_349 z_1_2_1_2_11_445) (join z_1_2_1_2_11_541 z_1_2_1_2_11_637))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_61 : safe 30600166805 30508773120 2 61 48 :=
  scan_sound 30600166805 30508773120 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_157 : safe 30600166805 30508773120 2 157 48 :=
  scan_sound 30600166805 30508773120 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_253 : safe 30600166805 30508773120 2 253 48 :=
  scan_sound 30600166805 30508773120 2 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(257814100641553,0),(3,0),(11,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_349 : safe 30600166805 30508773120 2 349 48 :=
  scan_sound 30600166805 30508773120 2 349 [(95,0),(3,0),(95,0),(5,0),(3,0),(597178778454337,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(867855988242265,0),(3,0),(890246873168305,0),(5,0),(3,0),(272456972090713,0),(17,0),(3,0),(5,0),(155,0),(3,0),(175415644329361,0),(13,0),(3,0),(11,0),(728226323771713,0),(3,0),(7,0),(5,0),(3,0),(65,0),(514459191099673,0),(3,0),(5,0),(7,0),(3,0),(431763880176913,0),(45070989820753,0),(3,0),(19,0),(4805,0),(3,0),(997729415186905,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_445 : safe 30600166805 30508773120 2 445 48 :=
  scan_sound 30600166805 30508773120 2 445 [(5,0),(3,0),(1006178253472561,0),(11,0),(3,0),(5,0),(951853267205857,0),(3,0),(556863830977609,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(678211936544881,0),(13,0),(3,0),(5,0),(1243600448195137,0),(3,0),(974517271401913,0),(17,0),(3,0),(7,0),(890266938769609,0),(3,0),(65,0),(5,0),(3,0),(76580635903081,0),(7,0),(3,0),(5,0),(11,0),(3,0),(4805,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_541 : safe 30600166805 30508773120 2 541 48 :=
  scan_sound 30600166805 30508773120 2 541 [(1206025642891561,0),(3,0),(5,0),(129127054699945,0),(3,0),(19,0),(7,0),(3,0),(143678696107657,0),(13,0),(3,0),(155,0),(5,0),(3,0),(1258539210643969,0),(439270805615065,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(494753093461369,0),(19,0),(3,0),(1915061550867985,0),(5,0),(3,0),(688395992658721,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(2200149826369177,0),(3,0),(444836297494177,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0),(2012995423933537,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_637 : safe 30600166805 30508773120 2 637 17 :=
  scan_sound 30600166805 30508773120 2 637 [(7,0),(3,0),(756298956022705,0),(1672632269703529,0),(3,0),(655000038221953,0),(11,0),(3,0),(23465,0),(5,0),(3,0),(65,0),(1998834669270457,0),(3,0),(5,0),(23,0),(3,0)] (by decide)
private lemma b_1_2_1_2_12 : barrier 30600166805 30508773120 2 := block (n:=305) (join (join z_1_2_1_2_12_61 (join z_1_2_1_2_12_157 z_1_2_1_2_12_253)) (join (join z_1_2_1_2_12_349 z_1_2_1_2_12_445) (join z_1_2_1_2_12_541 z_1_2_1_2_12_637))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_61 : safe 30600166805 30508773120 3 61 48 :=
  scan_sound 30600166805 30508773120 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_157 : safe 30600166805 30508773120 3 157 48 :=
  scan_sound 30600166805 30508773120 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_253 : safe 30600166805 30508773120 3 253 36 :=
  scan_sound 30600166805 30508773120 3 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0)] (by decide)
private lemma b_1_2_1_2_13 : barrier 30600166805 30508773120 3 := block (n:=132) (join z_1_2_1_2_13_61 (join z_1_2_1_2_13_157 z_1_2_1_2_13_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_14_61 : safe 30600166805 30508773120 4 61 21 :=
  scan_sound 30600166805 30508773120 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_2_1_2_14 : barrier 30600166805 30508773120 4 := block (n:=21) z_1_2_1_2_14_61 (by decide)
private lemma b_1_2_1_2_15 : barrier 30600166805 30508773120 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_2_16 : barrier 30600166805 30508773120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_2_1 : certified 30600166805 30508773120 [] := by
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

private lemma row_1_2_1_2 : certified 518646895 508479552 [59] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ => quick 1562237290115 (by decide)) (takeCase (fun _ => quick 8969151570649 (by decide)) (takeCase (fun _ => quick 2676822035697851 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [59] := branch (takeCase (fun _ => quick 122889750001 (by decide)) (takeCase (fun _ => quick 25051559797571 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [59] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_6 : certified 478981299117295 469607307720768 [59] := branch (takeCase (fun _ => quick 4420448559103537 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 59] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_61 : safe 22703349565 22653711360 1 61 48 :=
  scan_sound 22703349565 22653711360 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_157 : safe 22703349565 22653711360 1 157 48 :=
  scan_sound 22703349565 22653711360 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_253 : safe 22703349565 22653711360 1 253 48 :=
  scan_sound 22703349565 22653711360 1 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_349 : safe 22703349565 22653711360 1 349 48 :=
  scan_sound 22703349565 22653711360 1 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_445 : safe 22703349565 22653711360 1 445 48 :=
  scan_sound 22703349565 22653711360 1 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(761674011041,0),(3,0),(320467678477,0),(1109233078343,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(125398197943,0),(13,0),(3,0),(5,0),(615077310767,0),(3,0),(2215481040379,0),(17,0),(3,0),(7,0),(1366462537523,0),(3,0),(2078208895135,0),(5,0),(3,0),(1728512644573,0),(7,0),(3,0),(5,0),(11,0),(3,0),(1113861440353,0),(541032760283,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_541 : safe 22703349565 22653711360 1 541 48 :=
  scan_sound 22703349565 22653711360 1 541 [(27597934013,0),(3,0),(5,0),(1478573964803,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(1500290297587,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(2245107428393,0),(3,0),(7,0),(11,0),(3,0),(981398697883,0),(19,0),(3,0),(1440710123161,0),(5,0),(3,0),(220087970623,0),(1155477781649,0),(3,0),(5,0),(95,0),(3,0),(13,0),(2429478407093,0),(3,0),(941919819265,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0),(1756760292383,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_637 : safe 22703349565 22653711360 1 637 48 :=
  scan_sound 22703349565 22653711360 1 637 [(7,0),(3,0),(1152118792681,0),(115,0),(3,0),(2042723123599,0),(11,0),(3,0),(2933363323981,0),(5,0),(3,0),(1882680664723,0),(2856680107397,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1070610845897,0),(3,0),(1415822643061,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(288901189235,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(2739261038933,0),(3,0),(23,0),(5,0),(3,0),(1750148056903,0),(7,0),(3,0),(5,0),(65,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_733 : safe 22703349565 22653711360 1 733 48 :=
  scan_sound 22703349565 22653711360 1 733 [(1154389691645,0),(3,0),(11,0),(1787879777603,0),(3,0),(155,0),(5,0),(3,0),(7,0),(2763628339751,0),(3,0),(5,0),(2639114712869,0),(3,0),(2484450518257,0),(7,0),(3,0),(13,0),(1031391204713,0),(3,0),(2362183499029,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(3332976202259,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1403227290433,0),(1716147810491,0),(3,0),(5,0),(19,0),(3,0),(676649925349,0),(6437575007,0),(3,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_829 : safe 22703349565 22653711360 1 829 43 :=
  scan_sound 22703349565 22653711360 1 829 [(1029322187933,0),(3,0),(7,0),(5,0),(3,0),(717020325583,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(1558402037957,0),(3,0),(65,0),(206955088523,0),(3,0),(1574542518583,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(3584996949869,0),(3,0),(2998947022969,0),(65,0),(3,0),(680670585631,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(2129685506651,0),(3,0),(95,0),(11,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 22703349565 22653711360 1 := block (n:=427) (join (join (join z_1_2_2_1_11_61 z_1_2_2_1_11_157) (join z_1_2_2_1_11_253 z_1_2_2_1_11_349)) (join (join z_1_2_2_1_11_445 z_1_2_2_1_11_541) (join z_1_2_2_1_11_637 (join z_1_2_2_1_11_733 z_1_2_2_1_11_829)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_61 : safe 22703349565 22653711360 2 61 48 :=
  scan_sound 22703349565 22653711360 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_157 : safe 22703349565 22653711360 2 157 48 :=
  scan_sound 22703349565 22653711360 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_253 : safe 22703349565 22653711360 2 253 48 :=
  scan_sound 22703349565 22653711360 2 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_349 : safe 22703349565 22653711360 2 349 48 :=
  scan_sound 22703349565 22653711360 2 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_445 : safe 22703349565 22653711360 2 445 48 :=
  scan_sound 22703349565 22653711360 2 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(97460833689665,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(684949668275753,0),(13,0),(3,0),(5,0),(96950439656825,0),(3,0),(916841135242289,0),(17,0),(3,0),(7,0),(1063676784645569,0),(3,0),(65,0),(5,0),(3,0),(1090277014837601,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_541 : safe 22703349565 22653711360 2 541 48 :=
  scan_sound 22703349565 22653711360 2 541 [(1265703731624993,0),(3,0),(5,0),(1183128768004769,0),(3,0),(19,0),(7,0),(3,0),(973836110978177,0),(13,0),(3,0),(155,0),(5,0),(3,0),(1139020091932985,0),(488018623607633,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(820130642157041,0),(19,0),(3,0),(726109492904393,0),(5,0),(3,0),(1109185860230489,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(1193556942032657,0),(3,0),(78149994303449,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0),(71929681906073,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_637 : safe 22703349565 22653711360 2 637 48 :=
  scan_sound 22703349565 22653711360 2 637 [(7,0),(3,0),(368637224063849,0),(881232651134561,0),(3,0),(496427925634745,0),(11,0),(3,0),(23465,0),(5,0),(3,0),(65,0),(1832559659798321,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1265883185761577,0),(3,0),(2072188741295249,0),(7,0),(3,0),(1818223697565617,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(2074438254859745,0),(19,0),(3,0),(7,0),(2037593714732369,0),(3,0),(23,0),(5,0),(3,0),(2106334963397129,0),(7,0),(3,0),(5,0),(1696158461846105,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_733 : safe 22703349565 22653711360 2 733 48 :=
  scan_sound 22703349565 22653711360 2 733 [(95,0),(3,0),(11,0),(1323277860667937,0),(3,0),(550133652905849,0),(5,0),(3,0),(7,0),(1195627309133897,0),(3,0),(5,0),(65,0),(3,0),(893317709937593,0),(7,0),(3,0),(13,0),(155,0),(3,0),(1560323020408529,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(1907862322090241,0),(3,0),(7,0),(13,0),(3,0),(886537092858401,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(155,0),(3,0),(5,0),(19,0),(3,0),(2622782781628145,0),(1918239307209497,0),(3,0),(854667386426705,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_829 : safe 22703349565 22653711360 2 829 43 :=
  scan_sound 22703349565 22653711360 2 829 [(1103509359546593,0),(3,0),(7,0),(5,0),(3,0),(564495489978425,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(2088933711406001,0),(3,0),(2673450973065977,0),(3274020200922257,0),(3,0),(2976472288090409,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(839438540130305,0),(3,0),(95,0),(2678323838759105,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(987489370200689,0),(3,0),(1127611174408073,0),(11,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 22703349565 22653711360 2 := block (n:=427) (join (join (join z_1_2_2_1_12_61 z_1_2_2_1_12_157) (join z_1_2_2_1_12_253 z_1_2_2_1_12_349)) (join (join z_1_2_2_1_12_445 z_1_2_2_1_12_541) (join z_1_2_2_1_12_637 (join z_1_2_2_1_12_733 z_1_2_2_1_12_829)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_61 : safe 22703349565 22653711360 3 61 48 :=
  scan_sound 22703349565 22653711360 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_157 : safe 22703349565 22653711360 3 157 48 :=
  scan_sound 22703349565 22653711360 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_253 : safe 22703349565 22653711360 3 253 48 :=
  scan_sound 22703349565 22653711360 3 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 22703349565 22653711360 3 := block (n:=144) (join z_1_2_2_1_13_61 (join z_1_2_2_1_13_157 z_1_2_2_1_13_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_61 : safe 22703349565 22653711360 4 61 24 :=
  scan_sound 22703349565 22653711360 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 22703349565 22653711360 4 := block (n:=24) z_1_2_2_1_14_61 (by decide)
private lemma b_1_2_2_1_15 : barrier 22703349565 22653711360 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 22703349565 22653711360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 22703349565 22653711360 [] := by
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

private lemma row_1_2_2_1 : certified 384802535 377561856 [59] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 706817980075 (by decide)) (takeCase (fun _ => quick 2471782658897 (by decide)) (takeCase (fun _ => quick 1168133882411491 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [59] := branch (takeCase (fun _ => quick 67590780695 (by decide)) (takeCase (fun _ => quick 39898039536781 (by decide)) (takeCase (fun _ => quick 213199466341199 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [59] := branch (takeCase (fun _ => quick 125071773853847 (by decide)) (takeCase (fun _ => quick 2753370429957157 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5 : certified 355373221925735 349049517320448 [59] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 59] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [59] := branch (takeCase (fun _ => quick 33444225919 (by decide)) (takeCase (fun _ => quick 4645977020813 (by decide)) (takeCase (fun _ => quick 181081113442519 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [59] := branch (takeCase (fun _ => quick 2363466618529 (by decide)) (takeCase (fun _ => quick 164078871657683 (by decide)) (takeCase (fun _ => quick 6268039755549769 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [59] := branch (takeCase (fun _ => quick 1649530841803489 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 59] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [59] := branch (takeCase (fun _ => quick 376820697305 (by decide)) (takeCase (fun _ => quick 631317390345979 (by decide)) (takeCase (fun _ => quick 3752817571804481 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [59] := branch (takeCase (fun _ => quick 37500888826535 (by decide)) (takeCase (fun _ => quick 18904349984873869 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 59] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 59] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [59] := branch (takeCase (fun _ => quick 328623215465033 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 59] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [31, 59] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 59] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_61 : safe 18754940945 18682675200 1 61 48 :=
  scan_sound 18754940945 18682675200 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_157 : safe 18754940945 18682675200 1 157 48 :=
  scan_sound 18754940945 18682675200 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_253 : safe 18754940945 18682675200 1 253 48 :=
  scan_sound 18754940945 18682675200 1 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(125417187683,0),(5,0),(3,0),(331143436361,0),(453949330939,0),(3,0),(5,0),(336633781537,0),(3,0),(244718077949,0),(324849106543,0),(3,0),(7,0),(17,0),(3,0),(169656830033,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(35145609847,0),(3,0),(65,0),(947260844893,0),(3,0),(191678617817,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(644395635199,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(1166010228527,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_349 : safe 18754940945 18682675200 1 349 48 :=
  scan_sound 18754940945 18682675200 1 349 [(1241724707641,0),(3,0),(295,0),(5,0),(3,0),(70147173251,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(736143707713,0),(3,0),(13,0),(95,0),(3,0),(576886107083,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(1012042138057,0),(3,0),(1235084377829,0),(13,0),(3,0),(11,0),(207013381501,0),(3,0),(7,0),(5,0),(3,0),(383816365511,0),(974460135889,0),(3,0),(5,0),(7,0),(3,0),(1480982359259,0),(155,0),(3,0),(19,0),(1463799282931,0),(3,0),(1624368968783,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_445 : safe 18754940945 18682675200 1 445 37 :=
  scan_sound 18754940945 18682675200 1 445 [(5,0),(3,0),(480004298741,0),(11,0),(3,0),(5,0),(1200626565517,0),(3,0),(513952876169,0),(1656500586043,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(1657957716971,0),(13,0),(3,0),(5,0),(102349007107,0),(3,0),(395841539039,0),(17,0),(3,0),(7,0),(1403856068791,0),(3,0),(805811061683,0),(5,0),(3,0),(955272875801,0),(7,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 18754940945 18682675200 1 := block (n:=229) (join (join z_1_3_1_1_11_61 z_1_3_1_1_11_157) (join z_1_3_1_1_11_253 (join z_1_3_1_1_11_349 z_1_3_1_1_11_445))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_61 : safe 18754940945 18682675200 2 61 48 :=
  scan_sound 18754940945 18682675200 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_157 : safe 18754940945 18682675200 2 157 48 :=
  scan_sound 18754940945 18682675200 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_253 : safe 18754940945 18682675200 2 253 48 :=
  scan_sound 18754940945 18682675200 2 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(51890854462549,0),(3,0),(5,0),(95,0),(3,0),(132714484164229,0),(29818433429821,0),(3,0),(7,0),(17,0),(3,0),(167669529260221,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(58316861919661,0),(3,0),(95,0),(140300211703621,0),(3,0),(346250172086221,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(77877703832989,0),(3,0),(5,0),(331235300544661,0),(3,0),(11,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_349 : safe 18754940945 18682675200 2 349 48 :=
  scan_sound 18754940945 18682675200 2 349 [(95,0),(3,0),(95,0),(5,0),(3,0),(241062462072709,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(71009667684349,0),(3,0),(86809917531061,0),(5,0),(3,0),(153605467013629,0),(17,0),(3,0),(5,0),(155,0),(3,0),(125678864301589,0),(13,0),(3,0),(11,0),(48400657602949,0),(3,0),(7,0),(5,0),(3,0),(65,0),(630267172960189,0),(3,0),(5,0),(7,0),(3,0),(316269613821589,0),(59204120209621,0),(3,0),(19,0),(155,0),(3,0),(509793919702141,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_445 : safe 18754940945 18682675200 2 445 37 :=
  scan_sound 18754940945 18682675200 2 445 [(5,0),(3,0),(31311227108149,0),(11,0),(3,0),(5,0),(204176574251941,0),(3,0),(534087062817709,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(34381135996789,0),(13,0),(3,0),(5,0),(145229299135621,0),(3,0),(196230651358429,0),(17,0),(3,0),(7,0),(150365318927149,0),(3,0),(65,0),(5,0),(3,0),(402646774410829,0),(7,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 18754940945 18682675200 2 := block (n:=229) (join (join z_1_3_1_1_12_61 z_1_3_1_1_12_157) (join z_1_3_1_1_12_253 (join z_1_3_1_1_12_349 z_1_3_1_1_12_445))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_61 : safe 18754940945 18682675200 3 61 48 :=
  scan_sound 18754940945 18682675200 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_157 : safe 18754940945 18682675200 3 157 48 :=
  scan_sound 18754940945 18682675200 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_253 : safe 18754940945 18682675200 3 253 48 :=
  scan_sound 18754940945 18682675200 3 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(25886062637115347,0),(5,0),(3,0),(33132317621744801,0),(5740131785284699,0),(3,0),(5,0),(29111694171439273,0),(3,0),(65,0),(62882346821788807,0),(3,0),(7,0),(17,0),(3,0),(23177413723806137,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(89429691123276397,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(131676312898829239,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(17676083580534983,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_349 : safe 18754940945 18682675200 3 349 9 :=
  scan_sound 18754940945 18682675200 3 349 [(42282986184057841,0),(3,0),(295,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 18754940945 18682675200 3 := block (n:=153) (join (join z_1_3_1_1_13_61 z_1_3_1_1_13_157) (join z_1_3_1_1_13_253 z_1_3_1_1_13_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_61 : safe 18754940945 18682675200 4 61 26 :=
  scan_sound 18754940945 18682675200 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 18754940945 18682675200 4 := block (n:=26) z_1_3_1_1_14_61 (by decide)
private lemma b_1_3_1_1_15 : barrier 18754940945 18682675200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 18754940945 18682675200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 18754940945 18682675200 [] := by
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

private lemma row_1_3_1_1 : certified 317880355 311377920 [59] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 199577776079 (by decide)) (takeCase (fun _ => quick 10244953950589 (by decide)) (takeCase (fun _ => quick 264193718614439 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [59] := branch (takeCase (fun _ => quick 15179358379 (by decide)) (takeCase (fun _ => quick 720453427793 (by decide)) (takeCase (fun _ => quick 324769578640099 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [59] := branch (takeCase (fun _ => quick 106558575771499 (by decide)) (takeCase (fun _ => quick 4551656065732241 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [59] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 59] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [59] := branch (takeCase (fun _ => quick 29302945043 (by decide)) (takeCase (fun _ => quick 1511554332937 (by decide)) (takeCase (fun _ => quick 112332007869323 (by decide)) (takeCase (fun _ => quick 11744210409112817 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [59] := branch (takeCase (fun _ => quick 2625484455053 (by decide)) (takeCase (fun _ => quick 58717009536343 (by decide)) (takeCase (fun _ => quick 956170259478293 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [59] := branch (takeCase (fun _ => quick 234762354366413 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 59] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [59] := branch (takeCase (fun _ => quick 1472291026021 (by decide)) (takeCase (fun _ => quick 79392219886559 (by decide)) (takeCase (fun _ => quick 287039928378541 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [59] := branch (takeCase (fun _ => quick 45993125911291 (by decide)) (takeCase (fun _ => quick 72544333016129 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 59] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [59] := branch (takeCase (fun _ => quick 19251796992227 (by decide)) (takeCase (fun _ => quick 105628298788729 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [59] := branch (takeCase (fun _ => quick 554182448004797 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 59] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 59] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [31, 59] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 59] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_11_61 : safe 356343877955 354973409280 1 61 48 :=
  scan_sound 356343877955 354973409280 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_11_157 : safe 356343877955 354973409280 1 157 48 :=
  scan_sound 356343877955 354973409280 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_11_253 : safe 356343877955 354973409280 1 253 48 :=
  scan_sound 356343877955 354973409280 1 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(12521246571377,0),(5,0),(3,0),(5131937245619,0),(15559360405369,0),(3,0),(5,0),(319089925243,0),(3,0),(5843542800815,0),(18055476210613,0),(3,0),(7,0),(17,0),(3,0),(3859637602955,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(7989559589005,0),(3,0),(65,0),(21809428673743,0),(3,0),(21267272915171,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(7223224867813,0),(3,0),(5,0),(65,0),(3,0),(11,0),(7,0),(3,0),(18431813902325,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_11_349 : safe 356343877955 354973409280 1 349 48 :=
  scan_sound 356343877955 354973409280 1 349 [(16323689902339,0),(3,0),(295,0),(5,0),(3,0),(16837999211729,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(11408063744731,0),(3,0),(13,0),(95,0),(3,0),(16650383363177,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(5576389659187,0),(3,0),(25151059924007,0),(13,0),(3,0),(11,0),(6864264607279,0),(3,0),(7,0),(5,0),(3,0),(4819673641469,0),(4859171705611,0),(3,0),(5,0),(7,0),(3,0),(23501215254809,0),(155,0),(3,0),(19,0),(1737670585249,0),(3,0),(19685718432341,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_11_445 : safe 356343877955 354973409280 1 445 38 :=
  scan_sound 356343877955 354973409280 1 445 [(5,0),(3,0),(5351480039639,0),(11,0),(3,0),(5,0),(23063638911967,0),(3,0),(26404322577011,0),(5311719880249,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(23629074499529,0),(13,0),(3,0),(5,0),(33373184913745,0),(3,0),(31470307620485,0),(17,0),(3,0),(7,0),(25316930246989,0),(3,0),(16427999076833,0),(5,0),(3,0),(31416889282979,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_4_1_1_11 : barrier 356343877955 354973409280 1 := block (n:=230) (join (join z_1_4_1_1_11_61 z_1_4_1_1_11_157) (join z_1_4_1_1_11_253 (join z_1_4_1_1_11_349 z_1_4_1_1_11_445))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_12_61 : safe 356343877955 354973409280 2 61 48 :=
  scan_sound 356343877955 354973409280 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_12_157 : safe 356343877955 354973409280 2 157 48 :=
  scan_sound 356343877955 354973409280 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_12_253 : safe 356343877955 354973409280 2 253 48 :=
  scan_sound 356343877955 354973409280 2 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(500691739141879,0),(3,0),(5,0),(95,0),(3,0),(1220876673335815,0),(180065171661679,0),(3,0),(7,0),(17,0),(3,0),(5198970686326255,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(2744352045866815,0),(3,0),(95,0),(3106123301097031,0),(3,0),(4023958761088159,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1174330270001551,0),(3,0),(5,0),(1660547171832247,0),(3,0),(11,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_12_349 : safe 356343877955 354973409280 2 349 48 :=
  scan_sound 356343877955 354973409280 2 349 [(95,0),(3,0),(95,0),(5,0),(3,0),(3530236495576327,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(1619212139325871,0),(3,0),(878808787105303,0),(5,0),(3,0),(9400954500216751,0),(17,0),(3,0),(5,0),(155,0),(3,0),(906425621577271,0),(13,0),(3,0),(11,0),(4686858808640263,0),(3,0),(7,0),(5,0),(3,0),(65,0),(10580194173469423,0),(3,0),(5,0),(7,0),(3,0),(9016708894014391,0),(12373959582777463,0),(3,0),(19,0),(155,0),(3,0),(5979880495721263,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_12_445 : safe 356343877955 354973409280 2 445 38 :=
  scan_sound 356343877955 354973409280 2 445 [(5,0),(3,0),(13220006100332695,0),(11,0),(3,0),(5,0),(12622095064986727,0),(3,0),(1988081773821247,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(5655796047543127,0),(13,0),(3,0),(5,0),(5357764851416071,0),(3,0),(5891680671350095,0),(17,0),(3,0),(7,0),(4450716304140223,0),(3,0),(65,0),(5,0),(3,0),(14878810250437663,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_4_1_1_12 : barrier 356343877955 354973409280 2 := block (n:=230) (join (join z_1_4_1_1_12_61 z_1_4_1_1_12_157) (join z_1_4_1_1_12_253 (join z_1_4_1_1_12_349 z_1_4_1_1_12_445))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_13_61 : safe 356343877955 354973409280 3 61 48 :=
  scan_sound 356343877955 354973409280 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_13_157 : safe 356343877955 354973409280 3 157 9 :=
  scan_sound 356343877955 354973409280 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0)] (by decide)
private lemma b_1_4_1_1_13 : barrier 356343877955 354973409280 3 := block (n:=57) (join z_1_4_1_1_13_61 z_1_4_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_4_1_1_14_61 : safe 356343877955 354973409280 4 61 1 :=
  scan_sound 356343877955 354973409280 4 61 [(0,0)] (by decide)
private lemma b_1_4_1_1_14 : barrier 356343877955 354973409280 4 := block (n:=1) z_1_4_1_1_14_61 (by decide)
private lemma b_1_4_1_1_15 : barrier 356343877955 354973409280 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_4_1_1_16 : barrier 356343877955 354973409280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_4_1_1_1 : certified 356343877955 354973409280 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_4_1_1_11
  · exact b_1_4_1_1_12
  · exact b_1_4_1_1_13
  · exact b_1_4_1_1_14
  · exact b_1_4_1_1_15
  · exact b_1_4_1_1_16

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [59] := branch (takeCase row_1_4_1_1_1 (takeCase (fun _ => quick 19000495284437 (by decide)) (takeCase (fun _ => quick 136279665746479 (by decide)) (takeCase (fun _ => quick 9413449383477917 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [59] := branch (takeCase (fun _ => quick 591988891657 (by decide)) (takeCase (fun _ => quick 314832011474123 (by decide)) (takeCase (fun _ => quick 4628995133458417 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [59] := branch (takeCase (fun _ => quick 70032771863881 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 59] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [59] := branch (takeCase (fun _ => quick 1228624864001 (by decide)) (takeCase (fun _ => quick 421710641723379 (by decide)) (takeCase (fun _ => quick 1673653043070377 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [59] := branch (takeCase (fun _ => quick 9536385419135 (by decide)) (takeCase (fun _ => quick 7184637856311445 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 59] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [59] := branch (takeCase (fun _ => quick 11449736886439 (by decide)) (takeCase (fun _ => quick 2173461404368517 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [59] := branch (takeCase (fun _ => quick 474578037539449 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 59] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [59] := branch (takeCase (fun _ => quick 394501321958897 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 59] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [31, 59] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 59] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [59] := branch (takeCase (fun _ => quick 1258365776749 (by decide)) (takeCase (fun _ => quick 35114053011575 (by decide)) (takeCase (fun _ => quick 3769670241972469 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [59] := branch (takeCase (fun _ => quick 15022623064819 (by decide)) (takeCase (fun _ => quick 1702824352189865 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 59] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [59] := branch (takeCase (fun _ => quick 19662627059483 (by decide)) (takeCase (fun _ => quick 638387101701793 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [59] := branch (takeCase (fun _ => quick 159516539643653 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 59] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [59] := branch (takeCase (fun _ => quick 7325704437661 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 59] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_4_1 : certified 1396221750821885 1370261730001920 [59] := branch (takeCase (fun _ => quick 11837373221522027 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 59] := branch (takeCase row_1_5_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 59] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 59] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [59] := branch (takeCase (fun _ => quick 4106828263039 (by decide)) (takeCase (fun _ => quick 4024777992641165 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [59] := branch (takeCase (fun _ => quick 742342670949793 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 59] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [59] := branch (takeCase (fun _ => quick 432855177511385 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 59] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_3_1 : certified 1153400576765905 1131951495843840 [59] := branch (takeCase (fun _ => quick 6625878597261199 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 59] := branch (takeCase row_1_6_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 59] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 59] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [59] := branch (takeCase (fun _ => quick 93339456413029 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_2 : certified 1284221058062605 1259229298037760 [59] := branch (takeCase (fun _ => quick 12387907233022459 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 59] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2_1 : certified 952809172110965 935016853729280 [59] := branch (takeCase (fun _ => quick 3974663654612963 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 59] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 59] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 59] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 787103229135145 771008472557568 [59] := branch (takeCase (fun _ => quick 711503018953639 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 59] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 59] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 59] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 59] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 59] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 59] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 59] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 59] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_61 : safe 675385685 674611200 1 61 48 :=
  scan_sound 675385685 674611200 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_157 : safe 675385685 674611200 1 157 48 :=
  scan_sound 675385685 674611200 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_253 : safe 675385685 674611200 1 253 48 :=
  scan_sound 675385685 674611200 1 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_349 : safe 675385685 674611200 1 349 48 :=
  scan_sound 675385685 674611200 1 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_445 : safe 675385685 674611200 1 445 48 :=
  scan_sound 675385685 674611200 1 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_541 : safe 675385685 674611200 1 541 48 :=
  scan_sound 675385685 674611200 1 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_637 : safe 675385685 674611200 1 637 48 :=
  scan_sound 675385685 674611200 1 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_733 : safe 675385685 674611200 1 733 48 :=
  scan_sound 675385685 674611200 1 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_829 : safe 675385685 674611200 1 829 48 :=
  scan_sound 675385685 674611200 1 829 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(48124976149,0),(3,0),(18417465473,0),(65,0),(3,0),(107115220439,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(20257121779,0),(3,0),(95,0),(11,0),(3,0),(7,0),(115,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_925 : safe 675385685 674611200 1 925 48 :=
  scan_sound 675385685 674611200 1 925 [(5,0),(3,0),(155,0),(7,0),(3,0),(5,0),(22759709449,0),(3,0),(91251349973,0),(23,0),(3,0),(4485670859,0),(13,0),(3,0),(100469964281,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(34966526599,0),(3,0),(3364341683,0),(7,0),(3,0),(103457363489,0),(11,0),(3,0),(39642746231,0),(5,0),(3,0),(23,0),(155,0),(3,0),(5,0),(120624039709,0),(3,0),(7,0),(17,0),(3,0),(19,0),(85103210497,0),(3,0),(845,0),(5,0),(3,0),(13733771267,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_1021 : safe 675385685 674611200 1 1021 48 :=
  scan_sound 675385685 674611200 1 1021 [(133084110853,0),(3,0),(5,0),(13,0),(3,0),(44216842823,0),(49122704041,0),(3,0),(17,0),(65,0),(3,0),(7,0),(5,0),(3,0),(74982074777,0),(76814053603,0),(3,0),(5,0),(7,0),(3,0),(295,0),(95,0),(3,0),(11,0),(126091621717,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(121578503119,0),(3,0),(65,0),(90874669501,0),(3,0),(5278114409,0),(7,0),(3,0),(115,0),(5,0),(3,0),(6023965997,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_1117 : safe 675385685 674611200 1 1117 48 :=
  scan_sound 675385685 674611200 1 1117 [(65,0),(3,0),(19,0),(96207881371,0),(3,0),(7,0),(137253118537,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(19908038543,0),(133011830641,0),(3,0),(13,0),(19,0),(3,0),(111344872691,0),(5,0),(3,0),(7,0),(101814590443,0),(3,0),(5,0),(11,0),(3,0),(2411039333,0),(7,0),(3,0),(104470993499,0),(29,0),(3,0),(34341304841,0),(5,0),(3,0),(11,0),(146529628993,0),(3,0),(5,0),(17,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_1213 : safe 675385685 674611200 1 1213 48 :=
  scan_sound 675385685 674611200 1 1213 [(75266175301,0),(3,0),(103981730609,0),(23,0),(3,0),(1022925191,0),(5,0),(3,0),(23605824437,0),(77477620543,0),(3,0),(5,0),(164845777069,0),(3,0),(17,0),(11,0),(3,0),(29,0),(92185084177,0),(3,0),(7,0),(5,0),(3,0),(81536787347,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(69144033029,0),(142667798287,0),(3,0),(144240422651,0),(5,0),(3,0),(69069330857,0),(95,0),(3,0),(5,0),(295,0),(3,0),(155,0),(97759527991,0),(3,0),(125054261219,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_1309 : safe 675385685 674611200 1 1309 48 :=
  scan_sound 675385685 674611200 1 1309 [(7,0),(3,0),(13,0),(5,0),(3,0),(59679235367,0),(67150858633,0),(3,0),(5,0),(40307921119,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(10484309153,0),(29,0),(3,0),(95,0),(37,0),(3,0),(171150216101,0),(5,0),(3,0),(7,0),(174580613533,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(114112416727,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_1405 : safe 675385685 674611200 1 1405 48 :=
  scan_sound 675385685 674611200 1 1405 [(5,0),(3,0),(187162166897,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(9609752191,0),(3,0),(43599860459,0),(65,0),(3,0),(152462534681,0),(5,0),(3,0),(149427485807,0),(11,0),(3,0),(5,0),(149313723559,0),(3,0),(99811612883,0),(27237976021,0),(3,0),(31,0),(171696575947,0),(3,0),(7,0),(5,0),(3,0),(13,0),(115,0),(3,0),(5,0),(7,0),(3,0),(1235,0),(17926215091,0),(3,0),(155,0),(128325121057,0),(3,0),(116878833581,0),(5,0),(3,0),(50460763427,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_1501 : safe 675385685 674611200 1 1501 48 :=
  scan_sound 675385685 674611200 1 1501 [(19,0),(3,0),(5,0),(11,0),(3,0),(82137042023,0),(17,0),(3,0),(37,0),(7,0),(3,0),(186760045451,0),(5,0),(3,0),(11,0),(139264099843,0),(3,0),(5,0),(29,0),(3,0),(23,0),(45040793671,0),(3,0),(7,0),(155,0),(3,0),(59886907361,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(148350084079,0),(3,0),(129573469403,0),(11,0),(3,0),(19,0),(120957000787,0),(3,0),(128728285151,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_1597 : safe 675385685 674611200 1 1597 48 :=
  scan_sound 675385685 674611200 1 1597 [(186253882309,0),(3,0),(72474419633,0),(7,0),(3,0),(96771930119,0),(115,0),(3,0),(167330201141,0),(5,0),(3,0),(62986292267,0),(215637392173,0),(3,0),(5,0),(203367561379,0),(3,0),(7,0),(23,0),(3,0),(65,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(37011872569,0),(3,0),(11,0),(65,0),(3,0),(101755187579,0),(168214184317,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_1693 : safe 675385685 674611200 1 1693 26 :=
  scan_sound 675385685 674611200 1 1693 [(113624791141,0),(3,0),(10178263889,0),(146073716827,0),(3,0),(13,0),(5,0),(3,0),(95,0),(29,0),(3,0),(5,0),(17,0),(3,0),(213051882233,0),(145249960771,0),(3,0),(11,0),(7,0),(3,0),(224440871741,0),(5,0),(3,0),(37,0),(65,0),(3,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 675385685 674611200 1 := block (n:=842) (join (join (join (join z_2_1_1_1_11_61 z_2_1_1_1_11_157) (join z_2_1_1_1_11_253 z_2_1_1_1_11_349)) (join (join z_2_1_1_1_11_445 z_2_1_1_1_11_541) (join z_2_1_1_1_11_637 (join z_2_1_1_1_11_733 z_2_1_1_1_11_829)))) (join (join (join z_2_1_1_1_11_925 z_2_1_1_1_11_1021) (join z_2_1_1_1_11_1117 z_2_1_1_1_11_1213)) (join (join z_2_1_1_1_11_1309 z_2_1_1_1_11_1405) (join z_2_1_1_1_11_1501 (join z_2_1_1_1_11_1597 z_2_1_1_1_11_1693))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_61 : safe 675385685 674611200 2 61 48 :=
  scan_sound 675385685 674611200 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_157 : safe 675385685 674611200 2 157 48 :=
  scan_sound 675385685 674611200 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_253 : safe 675385685 674611200 2 253 48 :=
  scan_sound 675385685 674611200 2 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_349 : safe 675385685 674611200 2 349 48 :=
  scan_sound 675385685 674611200 2 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_445 : safe 675385685 674611200 2 445 48 :=
  scan_sound 675385685 674611200 2 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_541 : safe 675385685 674611200 2 541 48 :=
  scan_sound 675385685 674611200 2 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_637 : safe 675385685 674611200 2 637 48 :=
  scan_sound 675385685 674611200 2 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_733 : safe 675385685 674611200 2 733 48 :=
  scan_sound 675385685 674611200 2 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_829 : safe 675385685 674611200 2 829 48 :=
  scan_sound 675385685 674611200 2 829 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(53980220189257,0),(3,0),(95,0),(57336523241737,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(84946673259577,0),(3,0),(12550451833873,0),(11,0),(3,0),(7,0),(1235,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_925 : safe 675385685 674611200 2 925 48 :=
  scan_sound 675385685 674611200 2 925 [(5,0),(3,0),(20132896378033,0),(7,0),(3,0),(5,0),(17771351193697,0),(3,0),(82189848163273,0),(23,0),(3,0),(103092601184137,0),(13,0),(3,0),(110048603958337,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(45740283982657,0),(3,0),(65,0),(7,0),(3,0),(37389592842577,0),(11,0),(3,0),(54925360009057,0),(5,0),(3,0),(23,0),(845,0),(3,0),(5,0),(2015,0),(3,0),(7,0),(17,0),(3,0),(19,0),(21754102021393,0),(3,0),(33328083401017,0),(5,0),(3,0),(82069037159833,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_1021 : safe 675385685 674611200 2 1021 48 :=
  scan_sound 675385685 674611200 2 1021 [(19577910449833,0),(3,0),(5,0),(13,0),(3,0),(103718593447873,0),(95,0),(3,0),(17,0),(118537988132113,0),(3,0),(7,0),(5,0),(3,0),(65,0),(14985783968473,0),(3,0),(5,0),(7,0),(3,0),(113152354709593,0),(88823210497537,0),(3,0),(11,0),(65,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(89072280495217,0),(3,0),(47880898979113,0),(30191327638297,0),(3,0),(111003104898337,0),(7,0),(3,0),(73079162817937,0),(5,0),(3,0),(95,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_1117 : safe 675385685 674611200 2 1117 48 :=
  scan_sound 675385685 674611200 2 1117 [(71120562842857,0),(3,0),(19,0),(95612168169577,0),(3,0),(7,0),(53484885979873,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(95,0),(65,0),(3,0),(13,0),(19,0),(3,0),(137389392494137,0),(5,0),(3,0),(7,0),(74790669826633,0),(3,0),(5,0),(11,0),(3,0),(94942029618793,0),(7,0),(3,0),(47443105232617,0),(29,0),(3,0),(108714075932257,0),(5,0),(3,0),(11,0),(102952142470033,0),(3,0),(5,0),(17,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_1213 : safe 675385685 674611200 2 1213 48 :=
  scan_sound 675385685 674611200 2 1213 [(123630129994537,0),(3,0),(178227041759857,0),(23,0),(3,0),(95,0),(5,0),(3,0),(48568289501833,0),(65,0),(3,0),(5,0),(196372879804537,0),(3,0),(17,0),(11,0),(3,0),(29,0),(181620650955313,0),(3,0),(7,0),(5,0),(3,0),(5132020666873,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(65,0),(18120804802033,0),(3,0),(65,0),(5,0),(3,0),(90283381536673,0),(88235013911353,0),(3,0),(5,0),(118800129064657,0),(3,0),(165164124024313,0),(1235,0),(3,0),(155,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_1309 : safe 675385685 674611200 2 1309 48 :=
  scan_sound 675385685 674611200 2 1309 [(7,0),(3,0),(13,0),(5,0),(3,0),(33400843118593,0),(182139482148193,0),(3,0),(5,0),(155,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(65,0),(29,0),(3,0),(124030513789537,0),(37,0),(3,0),(136727061738217,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(246782866015393,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_1405 : safe 675385685 674611200 2 1405 48 :=
  scan_sound 675385685 674611200 2 1405 [(5,0),(3,0),(238969191094513,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(97839803494417,0),(3,0),(50816464917577,0),(70733084514553,0),(3,0),(65,0),(5,0),(3,0),(65,0),(11,0),(3,0),(5,0),(83361035817217,0),(3,0),(2945,0),(178297211912137,0),(3,0),(31,0),(65,0),(3,0),(7,0),(5,0),(3,0),(13,0),(13671897593713,0),(3,0),(5,0),(7,0),(3,0),(242894112924193,0),(123495691039417,0),(3,0),(236368980652177,0),(95,0),(3,0),(2945,0),(5,0),(3,0),(227634109420633,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_1501 : safe 675385685 674611200 2 1501 48 :=
  scan_sound 675385685 674611200 2 1501 [(19,0),(3,0),(5,0),(11,0),(3,0),(65,0),(17,0),(3,0),(37,0),(7,0),(3,0),(52898266782217,0),(5,0),(3,0),(11,0),(95,0),(3,0),(5,0),(29,0),(3,0),(23,0),(845,0),(3,0),(7,0),(79283976692233,0),(3,0),(44434572459217,0),(5,0),(3,0),(296052727046113,0),(7,0),(3,0),(5,0),(314651283130417,0),(3,0),(49079892389353,0),(11,0),(3,0),(19,0),(231962220959353,0),(3,0),(5297614710097,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_1597 : safe 675385685 674611200 2 1597 48 :=
  scan_sound 675385685 674611200 2 1597 [(60021491926057,0),(3,0),(57074293088113,0),(7,0),(3,0),(95,0),(44025792989473,0),(3,0),(65117859142537,0),(5,0),(3,0),(89183619626953,0),(65,0),(3,0),(5,0),(147384850020697,0),(3,0),(7,0),(23,0),(3,0),(155,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(286017610074817,0),(3,0),(11,0),(27220810100977,0),(3,0),(845,0),(186411031014553,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_1693 : safe 675385685 674611200 2 1693 26 :=
  scan_sound 675385685 674611200 2 1693 [(65,0),(3,0),(5313550067377,0),(2015,0),(3,0),(13,0),(5,0),(3,0),(62132081796553,0),(29,0),(3,0),(5,0),(17,0),(3,0),(95,0),(196935626449177,0),(3,0),(11,0),(7,0),(3,0),(273951258204697,0),(5,0),(3,0),(37,0),(155,0),(3,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 675385685 674611200 2 := block (n:=842) (join (join (join (join z_2_1_1_1_12_61 z_2_1_1_1_12_157) (join z_2_1_1_1_12_253 z_2_1_1_1_12_349)) (join (join z_2_1_1_1_12_445 z_2_1_1_1_12_541) (join z_2_1_1_1_12_637 (join z_2_1_1_1_12_733 z_2_1_1_1_12_829)))) (join (join (join z_2_1_1_1_12_925 z_2_1_1_1_12_1021) (join z_2_1_1_1_12_1117 z_2_1_1_1_12_1213)) (join (join z_2_1_1_1_12_1309 z_2_1_1_1_12_1405) (join z_2_1_1_1_12_1501 (join z_2_1_1_1_12_1597 z_2_1_1_1_12_1693))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_61 : safe 675385685 674611200 3 61 48 :=
  scan_sound 675385685 674611200 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_157 : safe 675385685 674611200 3 157 48 :=
  scan_sound 675385685 674611200 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_253 : safe 675385685 674611200 3 253 48 :=
  scan_sound 675385685 674611200 3 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_349 : safe 675385685 674611200 3 349 48 :=
  scan_sound 675385685 674611200 3 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_445 : safe 675385685 674611200 3 445 48 :=
  scan_sound 675385685 674611200 3 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_541 : safe 675385685 674611200 3 541 48 :=
  scan_sound 675385685 674611200 3 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_637 : safe 675385685 674611200 3 637 48 :=
  scan_sound 675385685 674611200 3 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_733 : safe 675385685 674611200 3 733 48 :=
  scan_sound 675385685 674611200 3 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_829 : safe 675385685 674611200 3 829 5 :=
  scan_sound 675385685 674611200 3 829 [(0,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 675385685 674611200 3 := block (n:=389) (join (join (join z_2_1_1_1_13_61 z_2_1_1_1_13_157) (join z_2_1_1_1_13_253 z_2_1_1_1_13_349)) (join (join z_2_1_1_1_13_445 z_2_1_1_1_13_541) (join z_2_1_1_1_13_637 (join z_2_1_1_1_13_733 z_2_1_1_1_13_829)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_61 : safe 675385685 674611200 4 61 48 :=
  scan_sound 675385685 674611200 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_157 : safe 675385685 674611200 4 157 31 :=
  scan_sound 675385685 674611200 4 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 675385685 674611200 4 := block (n:=79) (join z_2_1_1_1_14_61 z_2_1_1_1_14_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_61 : safe 675385685 674611200 5 61 14 :=
  scan_sound 675385685 674611200 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 675385685 674611200 5 := block (n:=14) z_2_1_1_1_15_61 (by decide)
private lemma b_2_1_1_1_16 : barrier 675385685 674611200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 675385685 674611200 [] := by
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
private lemma z_2_1_1_1_21_61 : safe 39847755415 39813304320 1 61 48 :=
  scan_sound 39847755415 39813304320 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_157 : safe 39847755415 39813304320 1 157 48 :=
  scan_sound 39847755415 39813304320 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_253 : safe 39847755415 39813304320 1 253 48 :=
  scan_sound 39847755415 39813304320 1 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_349 : safe 39847755415 39813304320 1 349 48 :=
  scan_sound 39847755415 39813304320 1 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_445 : safe 39847755415 39813304320 1 445 48 :=
  scan_sound 39847755415 39813304320 1 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_541 : safe 39847755415 39813304320 1 541 48 :=
  scan_sound 39847755415 39813304320 1 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_637 : safe 39847755415 39813304320 1 637 48 :=
  scan_sound 39847755415 39813304320 1 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_733 : safe 39847755415 39813304320 1 733 48 :=
  scan_sound 39847755415 39813304320 1 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_829 : safe 39847755415 39813304320 1 829 48 :=
  scan_sound 39847755415 39813304320 1 829 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_925 : safe 39847755415 39813304320 1 925 48 :=
  scan_sound 39847755415 39813304320 1 925 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1021 : safe 39847755415 39813304320 1 1021 48 :=
  scan_sound 39847755415 39813304320 1 1021 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1117 : safe 39847755415 39813304320 1 1117 48 :=
  scan_sound 39847755415 39813304320 1 1117 [(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(2981967770281,0),(5,0),(3,0),(7,0),(3937705003025,0),(3,0),(5,0),(11,0),(3,0),(2828749657567,0),(7,0),(3,0),(717540953185,0),(29,0),(3,0),(5893279329931,0),(5,0),(3,0),(11,0),(4802634038963,0),(3,0),(5,0),(17,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1213 : safe 39847755415 39813304320 1 1213 48 :=
  scan_sound 39847755415 39813304320 1 1213 [(6313375095935,0),(3,0),(7041533343619,0),(23,0),(3,0),(7217545814821,0),(5,0),(3,0),(3183395255503,0),(3294383617229,0),(3,0),(5,0),(323130723383,0),(3,0),(17,0),(11,0),(3,0),(29,0),(4120835636003,0),(3,0),(7,0),(5,0),(3,0),(8123636796553,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(5768635298239,0),(1088577194813,0),(3,0),(4317837467713,0),(5,0),(3,0),(7977563108203,0),(95,0),(3,0),(5,0),(295,0),(3,0),(155,0),(5874527201333,0),(3,0),(405726409849,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1309 : safe 39847755415 39813304320 1 1309 48 :=
  scan_sound 39847755415 39813304320 1 1309 [(7,0),(3,0),(13,0),(5,0),(3,0),(1963755066373,0),(10508629050635,0),(3,0),(5,0),(7038178438061,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(2450313667795,0),(29,0),(3,0),(95,0),(37,0),(3,0),(3859080005023,0),(5,0),(3,0),(7,0),(5459885178887,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(3073122559253,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1405 : safe 39847755415 39813304320 1 1405 48 :=
  scan_sound 39847755415 39813304320 1 1405 [(5,0),(3,0),(5713123743043,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(3795421514381,0),(3,0),(7444727348497,0),(65,0),(3,0),(1882112886715,0),(5,0),(3,0),(10246945097053,0),(11,0),(3,0),(5,0),(1448028772997,0),(3,0),(6439231985737,0),(2253725574959,0),(3,0),(31,0),(4757907535793,0),(3,0),(7,0),(5,0),(3,0),(13,0),(115,0),(3,0),(5,0),(7,0),(3,0),(1235,0),(2092028780777,0),(3,0),(155,0),(11859724972883,0),(3,0),(405356417335,0),(5,0),(3,0),(9190431901753,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1501 : safe 39847755415 39813304320 1 1501 48 :=
  scan_sound 39847755415 39813304320 1 1501 [(19,0),(3,0),(5,0),(11,0),(3,0),(1993354833349,0),(17,0),(3,0),(37,0),(7,0),(3,0),(10229872395505,0),(5,0),(3,0),(11,0),(5902502493401,0),(3,0),(5,0),(29,0),(3,0),(23,0),(4476699710309,0),(3,0),(7,0),(155,0),(3,0),(9101841189523,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(3833807193053,0),(3,0),(3456334023649,0),(11,0),(3,0),(19,0),(8265193482953,0),(3,0),(3940246440109,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1597 : safe 39847755415 39813304320 1 1597 48 :=
  scan_sound 39847755415 39813304320 1 1597 [(11207529348095,0),(3,0),(5250265158403,0),(7,0),(3,0),(1118896969381,0),(115,0),(3,0),(2421805950031,0),(5,0),(3,0),(12549686580433,0),(5480130069431,0),(3,0),(5,0),(4959051139769,0),(3,0),(7,0),(23,0),(3,0),(65,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(3147102990107,0),(3,0),(11,0),(65,0),(3,0),(4646661062593,0),(11747822551463,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1693 : safe 39847755415 39813304320 1 1693 48 :=
  scan_sound 39847755415 39813304320 1 1693 [(6645611282399,0),(3,0),(10135751173603,0),(5261413152353,0),(3,0),(13,0),(5,0),(3,0),(95,0),(29,0),(3,0),(5,0),(17,0),(3,0),(3113305010779,0),(4218280288409,0),(3,0),(11,0),(7,0),(3,0),(11756482274023,0),(5,0),(3,0),(37,0),(65,0),(3,0),(5,0),(2185,0),(3,0),(17,0),(7468150933499,0),(3,0),(7,0),(2836918088093,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(802774155251,0),(3,0),(13,0),(3650892884117,0),(3,0),(872516846041,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1789 : safe 39847755415 39813304320 1 1789 48 :=
  scan_sound 39847755415 39813304320 1 1789 [(9745835711423,0),(3,0),(11,0),(5,0),(3,0),(7,0),(12123433610603,0),(3,0),(5,0),(13,0),(3,0),(9020698365073,0),(7,0),(3,0),(23,0),(17,0),(3,0),(95,0),(5,0),(3,0),(31,0),(9506401119749,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(12321682605013,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(95,0),(3,0),(5,0),(3479995775081,0),(3,0),(65,0),(10326089072339,0),(3,0),(1131615791287,0),(4541015158133,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1885 : safe 39847755415 39813304320 1 1885 48 :=
  scan_sound 39847755415 39813304320 1 1885 [(5,0),(3,0),(4795563652003,0),(31,0),(3,0),(5,0),(7,0),(3,0),(5048831235055,0),(11,0),(3,0),(7353274643569,0),(23,0),(3,0),(3897334905883,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(115,0),(15082517055119,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(65,0),(11341785513821,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(5740462551703,0),(5,0),(3,0),(9166645699993,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_1981 : safe 39847755415 39813304320 1 1981 48 :=
  scan_sound 39847755415 39813304320 1 1981 [(7,0),(3,0),(5,0),(12030263675393,0),(3,0),(11,0),(413484572459,0),(3,0),(13348834276303,0),(8716036066253,0),(3,0),(10337244734545,0),(5,0),(3,0),(7,0),(4855522038329,0),(3,0),(5,0),(5353317757475,0),(3,0),(43,0),(7,0),(3,0),(845,0),(5810475617903,0),(3,0),(19,0),(5,0),(3,0),(14155074147733,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(65,0),(3,0),(11,0),(29,0),(3,0),(10290229555981,0),(5,0),(3,0),(115,0),(19,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_2077 : safe 39847755415 39813304320 1 2077 48 :=
  scan_sound 39847755415 39813304320 1 2077 [(31,0),(3,0),(6064985383267,0),(1514657822177,0),(3,0),(209220664069,0),(95,0),(3,0),(7,0),(5,0),(3,0),(1086974843953,0),(11,0),(3,0),(5,0),(7,0),(3,0),(7069380764029,0),(3909807361283,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(6656217422803,0),(65,0),(3,0),(5,0),(3305135397755,0),(3,0),(7110259631263,0),(5176734215453,0),(3,0),(19,0),(7,0),(3,0),(5798142555979,0),(5,0),(3,0),(17,0),(115,0),(3,0),(5,0),(11,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_2173 : safe 39847755415 39813304320 1 2173 48 :=
  scan_sound 39847755415 39813304320 1 2173 [(41,0),(3,0),(7,0),(12576810461633,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(95,0),(3,0),(115,0),(47,0),(3,0),(13301286330439,0),(5,0),(3,0),(7,0),(16633680840239,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(11714730676351,0),(2102414114813,0),(3,0),(15959289536257,0),(5,0),(3,0),(13,0),(6132035522537,0),(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(14488728393529,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_2269 : safe 39847755415 39813304320 1 2269 22 :=
  scan_sound 39847755415 39813304320 1 2269 [(4221271420703,0),(3,0),(1056124120867,0),(5,0),(3,0),(43,0),(377566211531,0),(3,0),(5,0),(65,0),(3,0),(29,0),(155,0),(3,0),(10352188428187,0),(11,0),(3,0),(7,0),(5,0),(3,0),(10648110083623,0),(2086721518181,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 39847755415 39813304320 1 := block (n:=1126) (join (join (join (join z_2_1_1_1_21_61 (join z_2_1_1_1_21_157 z_2_1_1_1_21_253)) (join z_2_1_1_1_21_349 (join z_2_1_1_1_21_445 z_2_1_1_1_21_541))) (join (join z_2_1_1_1_21_637 (join z_2_1_1_1_21_733 z_2_1_1_1_21_829)) (join z_2_1_1_1_21_925 (join z_2_1_1_1_21_1021 z_2_1_1_1_21_1117)))) (join (join (join z_2_1_1_1_21_1213 (join z_2_1_1_1_21_1309 z_2_1_1_1_21_1405)) (join z_2_1_1_1_21_1501 (join z_2_1_1_1_21_1597 z_2_1_1_1_21_1693))) (join (join z_2_1_1_1_21_1789 (join z_2_1_1_1_21_1885 z_2_1_1_1_21_1981)) (join z_2_1_1_1_21_2077 (join z_2_1_1_1_21_2173 z_2_1_1_1_21_2269))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_61 : safe 39847755415 39813304320 2 61 48 :=
  scan_sound 39847755415 39813304320 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_157 : safe 39847755415 39813304320 2 157 48 :=
  scan_sound 39847755415 39813304320 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_253 : safe 39847755415 39813304320 2 253 48 :=
  scan_sound 39847755415 39813304320 2 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_349 : safe 39847755415 39813304320 2 349 48 :=
  scan_sound 39847755415 39813304320 2 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_445 : safe 39847755415 39813304320 2 445 48 :=
  scan_sound 39847755415 39813304320 2 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_541 : safe 39847755415 39813304320 2 541 48 :=
  scan_sound 39847755415 39813304320 2 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_637 : safe 39847755415 39813304320 2 637 48 :=
  scan_sound 39847755415 39813304320 2 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_733 : safe 39847755415 39813304320 2 733 48 :=
  scan_sound 39847755415 39813304320 2 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_829 : safe 39847755415 39813304320 2 829 48 :=
  scan_sound 39847755415 39813304320 2 829 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_925 : safe 39847755415 39813304320 2 925 48 :=
  scan_sound 39847755415 39813304320 2 925 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1021 : safe 39847755415 39813304320 2 1021 48 :=
  scan_sound 39847755415 39813304320 2 1021 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1117 : safe 39847755415 39813304320 2 1117 48 :=
  scan_sound 39847755415 39813304320 2 1117 [(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(5362035734263835,0),(5,0),(3,0),(7,0),(8044926877264715,0),(3,0),(5,0),(11,0),(3,0),(5067790213793195,0),(7,0),(3,0),(9802122040297259,0),(29,0),(3,0),(4023153971889683,0),(5,0),(3,0),(11,0),(2834828505191075,0),(3,0),(5,0),(17,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1213 : safe 39847755415 39813304320 2 1213 48 :=
  scan_sound 39847755415 39813304320 2 1213 [(4243385650454507,0),(3,0),(8554495913638211,0),(23,0),(3,0),(95,0),(5,0),(3,0),(784621253959691,0),(65,0),(3,0),(5,0),(6331413298004699,0),(3,0),(17,0),(11,0),(3,0),(29,0),(1951210496117891,0),(3,0),(7,0),(5,0),(3,0),(9601447951714139,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(65,0),(7921932337480643,0),(3,0),(65,0),(5,0),(3,0),(2159411425342931,0),(10299096360179483,0),(3,0),(5,0),(13336563686266979,0),(3,0),(4616248692829019,0),(1235,0),(3,0),(155,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1309 : safe 39847755415 39813304320 2 1309 48 :=
  scan_sound 39847755415 39813304320 2 1309 [(7,0),(3,0),(13,0),(5,0),(3,0),(9348346975133939,0),(13141543673891603,0),(3,0),(5,0),(155,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(65,0),(29,0),(3,0),(14158602951004691,0),(37,0),(3,0),(4989547301767979,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(4354226558332115,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1405 : safe 39847755415 39813304320 2 1405 48 :=
  scan_sound 39847755415 39813304320 2 1405 [(5,0),(3,0),(5341250243437763,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(2989210708150307,0),(3,0),(10531558664489291,0),(10689777961458779,0),(3,0),(65,0),(5,0),(3,0),(65,0),(11,0),(3,0),(5,0),(14765610958384115,0),(3,0),(2945,0),(11871854208541643,0),(3,0),(31,0),(65,0),(3,0),(7,0),(5,0),(3,0),(13,0),(2931706409494595,0),(3,0),(5,0),(7,0),(3,0),(4898929863560531,0),(10486436178062747,0),(3,0),(5518838162706851,0),(95,0),(3,0),(2945,0),(5,0),(3,0),(14864497271244923,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1501 : safe 39847755415 39813304320 2 1501 48 :=
  scan_sound 39847755415 39813304320 2 1501 [(19,0),(3,0),(5,0),(11,0),(3,0),(65,0),(17,0),(3,0),(37,0),(7,0),(3,0),(16576437613092491,0),(5,0),(3,0),(11,0),(95,0),(3,0),(5,0),(29,0),(3,0),(23,0),(845,0),(3,0),(7,0),(11409764735354507,0),(3,0),(11439912768701027,0),(5,0),(3,0),(15639605904771731,0),(7,0),(3,0),(5,0),(2219905707253379,0),(3,0),(5529034750520363,0),(11,0),(3,0),(19,0),(11133066450160859,0),(3,0),(4576979545707491,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1597 : safe 39847755415 39813304320 2 1597 48 :=
  scan_sound 39847755415 39813304320 2 1597 [(19734976331737835,0),(3,0),(7511793984458819,0),(7,0),(3,0),(95,0),(7972350535070291,0),(3,0),(14726793833577227,0),(5,0),(3,0),(20165688736783307,0),(65,0),(3,0),(5,0),(19797708633384827,0),(3,0),(7,0),(23,0),(3,0),(155,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(5138666235649331,0),(3,0),(11,0),(46762386529475,0),(3,0),(845,0),(20439228593454395,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1693 : safe 39847755415 39813304320 2 1693 48 :=
  scan_sound 39847755415 39813304320 2 1693 [(65,0),(3,0),(2522763036439043,0),(2015,0),(3,0),(13,0),(5,0),(3,0),(7094585784587723,0),(29,0),(3,0),(5,0),(17,0),(3,0),(95,0),(11383796572025531,0),(3,0),(11,0),(7,0),(3,0),(9679876021706171,0),(5,0),(3,0),(37,0),(155,0),(3,0),(5,0),(18274930133168843,0),(3,0),(17,0),(21517902036125939,0),(3,0),(7,0),(95,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(4474148156587475,0),(3,0),(14392155369669179,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1789 : safe 39847755415 39813304320 2 1789 48 :=
  scan_sound 39847755415 39813304320 2 1789 [(24622271420805227,0),(3,0),(11,0),(5,0),(3,0),(7,0),(9110204401195475,0),(3,0),(5,0),(13,0),(3,0),(25074383190838859,0),(7,0),(3,0),(23,0),(17,0),(3,0),(2015,0),(5,0),(3,0),(31,0),(95,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(14615359481408339,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(18981416431976123,0),(3,0),(5,0),(1046722806778523,0),(3,0),(26305028372658851,0),(95,0),(3,0),(8593964009428955,0),(8462355770437139,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1885 : safe 39847755415 39813304320 2 1885 48 :=
  scan_sound 39847755415 39813304320 2 1885 [(5,0),(3,0),(916910979919235,0),(31,0),(3,0),(5,0),(7,0),(3,0),(65,0),(11,0),(3,0),(1235,0),(23,0),(3,0),(21812679749793587,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(23732452185686555,0),(65,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(95,0),(15796534754658179,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(28484762450245787,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_1981 : safe 39847755415 39813304320 2 1981 25 :=
  scan_sound 39847755415 39813304320 2 1981 [(7,0),(3,0),(5,0),(95,0),(3,0),(11,0),(8732737103298899,0),(3,0),(2959214831752715,0),(21961877887847843,0),(3,0),(12869892932862155,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(20362577083673219,0),(3,0),(43,0),(7,0),(3,0),(3428149605273947,0),(19971887802272843,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 39847755415 39813304320 2 := block (n:=985) (join (join (join (join z_2_1_1_1_22_61 z_2_1_1_1_22_157) (join z_2_1_1_1_22_253 (join z_2_1_1_1_22_349 z_2_1_1_1_22_445))) (join (join z_2_1_1_1_22_541 z_2_1_1_1_22_637) (join z_2_1_1_1_22_733 (join z_2_1_1_1_22_829 z_2_1_1_1_22_925)))) (join (join (join z_2_1_1_1_22_1021 z_2_1_1_1_22_1117) (join z_2_1_1_1_22_1213 (join z_2_1_1_1_22_1309 z_2_1_1_1_22_1405))) (join (join z_2_1_1_1_22_1501 (join z_2_1_1_1_22_1597 z_2_1_1_1_22_1693)) (join z_2_1_1_1_22_1789 (join z_2_1_1_1_22_1885 z_2_1_1_1_22_1981))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_61 : safe 39847755415 39813304320 3 61 48 :=
  scan_sound 39847755415 39813304320 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_157 : safe 39847755415 39813304320 3 157 48 :=
  scan_sound 39847755415 39813304320 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_253 : safe 39847755415 39813304320 3 253 25 :=
  scan_sound 39847755415 39813304320 3 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 39847755415 39813304320 3 := block (n:=121) (join z_2_1_1_1_23_61 (join z_2_1_1_1_23_157 z_2_1_1_1_23_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_61 : safe 39847755415 39813304320 4 61 18 :=
  scan_sound 39847755415 39813304320 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 39847755415 39813304320 4 := block (n:=18) z_2_1_1_1_24_61 (by decide)
private lemma b_2_1_1_1_25 : barrier 39847755415 39813304320 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 39847755415 39813304320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 39847755415 39813304320 [] := by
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

private lemma row_2_1_1_1 : certified 11447215 11243520 [59] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 410109124633 (by decide)) (takeCase (fun _ => quick 25457356992443 (by decide)) (takeCase (fun _ => quick 623236465636993 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_61 : safe 20936956235 20934028800 1 61 48 :=
  scan_sound 20936956235 20934028800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_157 : safe 20936956235 20934028800 1 157 48 :=
  scan_sound 20936956235 20934028800 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_253 : safe 20936956235 20934028800 1 253 48 :=
  scan_sound 20936956235 20934028800 1 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_349 : safe 20936956235 20934028800 1 349 48 :=
  scan_sound 20936956235 20934028800 1 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_445 : safe 20936956235 20934028800 1 445 48 :=
  scan_sound 20936956235 20934028800 1 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_541 : safe 20936956235 20934028800 1 541 48 :=
  scan_sound 20936956235 20934028800 1 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_637 : safe 20936956235 20934028800 1 637 48 :=
  scan_sound 20936956235 20934028800 1 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_733 : safe 20936956235 20934028800 1 733 48 :=
  scan_sound 20936956235 20934028800 1 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_829 : safe 20936956235 20934028800 1 829 48 :=
  scan_sound 20936956235 20934028800 1 829 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_925 : safe 20936956235 20934028800 1 925 48 :=
  scan_sound 20936956235 20934028800 1 925 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1021 : safe 20936956235 20934028800 1 1021 48 :=
  scan_sound 20936956235 20934028800 1 1021 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1117 : safe 20936956235 20934028800 1 1117 48 :=
  scan_sound 20936956235 20934028800 1 1117 [(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(17,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1213 : safe 20936956235 20934028800 1 1213 48 :=
  scan_sound 20936956235 20934028800 1 1213 [(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1309 : safe 20936956235 20934028800 1 1309 48 :=
  scan_sound 20936956235 20934028800 1 1309 [(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(0,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1405 : safe 20936956235 20934028800 1 1405 48 :=
  scan_sound 20936956235 20934028800 1 1405 [(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(31,0),(0,0),(3,0),(7,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1501 : safe 20936956235 20934028800 1 1501 48 :=
  scan_sound 20936956235 20934028800 1 1501 [(19,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17,0),(3,0),(37,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(29,0),(3,0),(23,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1597 : safe 20936956235 20934028800 1 1597 48 :=
  scan_sound 20936956235 20934028800 1 1597 [(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(23,0),(3,0),(0,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1693 : safe 20936956235 20934028800 1 1693 48 :=
  scan_sound 20936956235 20934028800 1 1693 [(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(5,0),(3,0),(37,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(0,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1789 : safe 20936956235 20934028800 1 1789 48 :=
  scan_sound 20936956235 20934028800 1 1789 [(0,0),(3,0),(11,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(7,0),(3,0),(23,0),(17,0),(3,0),(0,0),(5,0),(3,0),(31,0),(0,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(0,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1885 : safe 20936956235 20934028800 1 1885 48 :=
  scan_sound 20936956235 20934028800 1 1885 [(5,0),(3,0),(0,0),(31,0),(3,0),(5,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(0,0),(0,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_1981 : safe 20936956235 20934028800 1 1981 48 :=
  scan_sound 20936956235 20934028800 1 1981 [(7,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(43,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(0,0),(3,0),(11,0),(29,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_2077 : safe 20936956235 20934028800 1 2077 48 :=
  scan_sound 20936956235 20934028800 1 2077 [(31,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(11,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_2173 : safe 20936956235 20934028800 1 2173 48 :=
  scan_sound 20936956235 20934028800 1 2173 [(41,0),(3,0),(7,0),(0,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(0,0),(3,0),(0,0),(47,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_2269 : safe 20936956235 20934028800 1 2269 48 :=
  scan_sound 20936956235 20934028800 1 2269 [(0,0),(3,0),(0,0),(5,0),(3,0),(43,0),(0,0),(3,0),(5,0),(0,0),(3,0),(29,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(7,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_2365 : safe 20936956235 20934028800 1 2365 48 :=
  scan_sound 20936956235 20934028800 1 2365 [(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(29,0),(3,0),(0,0),(19,0),(3,0),(0,0),(41,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(31,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_2461 : safe 20936956235 20934028800 1 2461 48 :=
  scan_sound 20936956235 20934028800 1 2461 [(23,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(0,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(17,0),(3,0),(43,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_2557 : safe 20936956235 20934028800 1 2557 48 :=
  scan_sound 20936956235 20934028800 1 2557 [(0,0),(3,0),(13,0),(11,0),(3,0),(17,0),(7,0),(3,0),(31,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(7,0),(23,0),(3,0),(19,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(43,0),(3,0),(37,0),(11,0),(3,0),(0,0),(5,0),(3,0),(7,0),(19,0),(3,0),(5,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_2653 : safe 20936956235 20934028800 1 2653 48 :=
  scan_sound 20936956235 20934028800 1 2653 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(37,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(13,0),(3,0),(41,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_2749 : safe 20936956235 20934028800 1 2749 48 :=
  scan_sound 20936956235 20934028800 1 2749 [(0,0),(3,0),(0,0),(5,0),(3,0),(31,0),(11,0),(3,0),(5,0),(0,0),(3,0),(17,0),(47,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(53,0),(3,0),(29,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(19,0),(0,0),(3,0),(0,0),(17,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_2845 : safe 20936956235 20934028800 1 2845 48 :=
  scan_sound 20936956235 20934028800 1 2845 [(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(47,0),(19,0),(3,0),(13,0),(5,0),(3,0),(0,0),(43,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(41,0),(3,0),(5,0),(0,0),(3,0),(23,0),(37,0),(3,0),(0,0),(29,0),(3,0),(7,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_2941 : safe 20936956235 20934028800 1 2941 48 :=
  scan_sound 20936956235 20934028800 1 2941 [(17,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(11,0),(19,0),(3,0),(29,0),(7,0),(3,0),(41,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(31,0),(3,0),(0,0),(23,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3037 : safe 20936956235 20934028800 1 3037 48 :=
  scan_sound 20936956235 20934028800 1 3037 [(0,0),(3,0),(0,0),(17,0),(3,0),(11,0),(0,0),(3,0),(43,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(37,0),(7,0),(3,0),(17,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(19,0),(3,0),(7,0),(29,0),(3,0),(13,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(53,0),(3,0),(31,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3133 : safe 20936956235 20934028800 1 3133 48 :=
  scan_sound 20936956235 20934028800 1 3133 [(13,0),(3,0),(0,0),(43,0),(3,0),(7,0),(5,0),(3,0),(47,0),(23,0),(3,0),(5,0),(7,0),(3,0),(29,0),(0,0),(3,0),(0,0),(0,0),(3,0),(19,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(31,0),(3,0),(23,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3229 : safe 20936956235 20934028800 1 3229 48 :=
  scan_sound 20936956235 20934028800 1 3229 [(0,0),(3,0),(53,0),(5,0),(3,0),(41,0),(7,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(29,0),(3,0),(17,0),(7,0),(3,0),(19,0),(11,0),(3,0),(37,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(31,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3325 : safe 20936956235 20934028800 1 3325 48 :=
  scan_sound 20936956235 20934028800 1 3325 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(47,0),(3,0),(13,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(31,0),(3,0),(17,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(43,0),(3,0),(19,0),(41,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3421 : safe 20936956235 20934028800 1 3421 48 :=
  scan_sound 20936956235 20934028800 1 3421 [(11,0),(3,0),(5,0),(23,0),(3,0),(47,0),(0,0),(3,0),(7,0),(19,0),(3,0),(11,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(23,0),(5,0),(3,0),(7,0),(59,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(31,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3517 : safe 20936956235 20934028800 1 3517 48 :=
  scan_sound 20936956235 20934028800 1 3517 [(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(53,0),(11,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(43,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(17,0),(37,0),(3,0),(0,0),(5,0),(3,0),(59,0),(13,0),(3,0),(5,0),(0,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3613 : safe 20936956235 20934028800 1 3613 48 :=
  scan_sound 20936956235 20934028800 1 3613 [(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(19,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(7,0),(41,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(13,0),(3,0),(29,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3709 : safe 20936956235 20934028800 1 3709 48 :=
  scan_sound 20936956235 20934028800 1 3709 [(0,0),(3,0),(47,0),(5,0),(3,0),(0,0),(61,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(37,0),(0,0),(3,0),(19,0),(5,0),(3,0),(23,0),(11,0),(3,0),(5,0),(13,0),(3,0),(0,0),(53,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(7,0),(3,0),(17,0),(0,0),(3,0),(0,0),(29,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3805 : safe 20936956235 20934028800 1 3805 48 :=
  scan_sound 20936956235 20934028800 1 3805 [(5,0),(3,0),(13,0),(37,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(43,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(53,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(13,0),(0,0),(3,0),(17,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3901 : safe 20936956235 20934028800 1 3901 48 :=
  scan_sound 20936956235 20934028800 1 3901 [(47,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(31,0),(3,0),(7,0),(0,0),(3,0),(0,0),(11,0),(3,0),(59,0),(5,0),(3,0),(37,0),(17,0),(3,0),(5,0),(0,0),(3,0),(11,0),(29,0),(3,0),(41,0),(23,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_3997 : safe 20936956235 20934028800 1 3997 48 :=
  scan_sound 20936956235 20934028800 1 3997 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(29,0),(37,0),(3,0),(11,0),(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(31,0),(17,0),(3,0),(7,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(61,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_4093 : safe 20936956235 20934028800 1 4093 48 :=
  scan_sound 20936956235 20934028800 1 4093 [(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(23,0),(3,0),(13,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(41,0),(3,0),(5,0),(11,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(23,0),(5,0),(3,0),(11,0),(43,0),(3,0),(5,0),(0,0),(3,0),(37,0),(47,0),(3,0),(53,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_4189 : safe 20936956235 20934028800 1 4189 48 :=
  scan_sound 20936956235 20934028800 1 4189 [(59,0),(3,0),(7,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(0,0),(3,0),(41,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(31,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_4285 : safe 20936956235 20934028800 1 4285 48 :=
  scan_sound 20936956235 20934028800 1 4285 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(11,0),(13,0),(3,0),(59,0),(31,0),(3,0),(19,0),(5,0),(3,0),(7,0),(29,0),(3,0),(5,0),(0,0),(3,0),(61,0),(7,0),(3,0),(0,0),(0,0),(3,0),(43,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(17,0),(3,0),(0,0),(5,0),(3,0),(29,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_4381 : safe 20936956235 20934028800 1 4381 48 :=
  scan_sound 20936956235 20934028800 1 4381 [(13,0),(3,0),(5,0),(41,0),(3,0),(0,0),(23,0),(3,0),(0,0),(53,0),(3,0),(7,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(43,0),(3,0),(11,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(61,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(41,0),(17,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_4477 : safe 20936956235 20934028800 1 4477 48 :=
  scan_sound 20936956235 20934028800 1 4477 [(11,0),(3,0),(0,0),(0,0),(3,0),(7,0),(67,0),(3,0),(0,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(23,0),(3,0),(5,0),(13,0),(3,0),(19,0),(7,0),(3,0),(0,0),(0,0),(3,0),(29,0),(5,0),(3,0),(47,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_4573 : safe 20936956235 20934028800 1 4573 48 :=
  scan_sound 20936956235 20934028800 1 4573 [(17,0),(3,0),(23,0),(19,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(0,0),(3,0),(43,0),(0,0),(3,0),(17,0),(11,0),(3,0),(7,0),(5,0),(3,0),(31,0),(0,0),(3,0),(5,0),(7,0),(3,0),(11,0),(41,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(59,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_4669 : safe 20936956235 20934028800 1 4669 48 :=
  scan_sound 20936956235 20934028800 1 4669 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(31,0),(3,0),(5,0),(43,0),(3,0),(0,0),(13,0),(3,0),(7,0),(37,0),(3,0),(0,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(53,0),(3,0),(0,0),(0,0),(3,0),(29,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(47,0),(3,0),(0,0),(7,0),(3,0),(67,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_4765 : safe 20936956235 20934028800 1 4765 48 :=
  scan_sound 20936956235 20934028800 1 4765 [(5,0),(3,0),(19,0),(13,0),(3,0),(5,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(17,0),(0,0),(3,0),(0,0),(61,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(47,0),(29,0),(3,0),(37,0),(13,0),(3,0),(23,0),(5,0),(3,0),(43,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_4861 : safe 20936956235 20934028800 1 4861 48 :=
  scan_sound 20936956235 20934028800 1 4861 [(0,0),(3,0),(5,0),(31,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(0,0),(67,0),(3,0),(5,0),(59,0),(3,0),(13,0),(0,0),(3,0),(7,0),(0,0),(3,0),(17,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_4957 : safe 20936956235 20934028800 1 4957 48 :=
  scan_sound 20936956235 20934028800 1 4957 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(13,0),(17,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(29,0),(3,0),(0,0),(0,0),(3,0),(11,0),(47,0),(3,0),(7,0),(5,0),(3,0),(0,0),(71,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_5053 : safe 20936956235 20934028800 1 5053 48 :=
  scan_sound 20936956235 20934028800 1 5053 [(31,0),(3,0),(13,0),(0,0),(3,0),(61,0),(5,0),(3,0),(37,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(47,0),(5,0),(3,0),(23,0),(7,0),(3,0),(5,0),(11,0),(3,0),(53,0),(37,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_5149 : safe 20936956235 20934028800 1 5149 48 :=
  scan_sound 20936956235 20934028800 1 5149 [(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(31,0),(0,0),(3,0),(71,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(41,0),(0,0),(3,0),(13,0),(5,0),(3,0),(17,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(13,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_5245 : safe 20936956235 20934028800 1 5245 48 :=
  scan_sound 20936956235 20934028800 1 5245 [(5,0),(3,0),(29,0),(59,0),(3,0),(5,0),(7,0),(3,0),(0,0),(19,0),(3,0),(23,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(17,0),(3,0),(11,0),(67,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(47,0),(3,0),(5,0),(13,0),(3,0),(17,0),(0,0),(3,0),(7,0),(73,0),(3,0),(0,0),(5,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_5341 : safe 20936956235 20934028800 1 5341 48 :=
  scan_sound 20936956235 20934028800 1 5341 [(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(53,0),(3,0),(11,0),(23,0),(3,0),(31,0),(5,0),(3,0),(7,0),(41,0),(3,0),(5,0),(19,0),(3,0),(0,0),(7,0),(3,0),(0,0),(17,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(61,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_5437 : safe 20936956235 20934028800 1 5437 48 :=
  scan_sound 20936956235 20934028800 1 5437 [(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(0,0),(3,0),(7,0),(5,0),(3,0),(53,0),(43,0),(3,0),(5,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(17,0),(3,0),(5,0),(23,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(37,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_5533 : safe 20936956235 20934028800 1 5533 48 :=
  scan_sound 20936956235 20934028800 1 5533 [(11,0),(3,0),(7,0),(29,0),(3,0),(23,0),(5,0),(3,0),(31,0),(7,0),(3,0),(5,0),(0,0),(3,0),(67,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(37,0),(3,0),(0,0),(7,0),(3,0),(29,0),(11,0),(3,0),(13,0),(5,0),(3,0),(71,0),(31,0),(3,0),(5,0),(41,0),(3,0),(7,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_5629 : safe 20936956235 20934028800 1 5629 48 :=
  scan_sound 20936956235 20934028800 1 5629 [(13,0),(3,0),(43,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(53,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(41,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(29,0),(3,0),(0,0),(7,0),(3,0),(59,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_5725 : safe 20936956235 20934028800 1 5725 48 :=
  scan_sound 20936956235 20934028800 1 5725 [(5,0),(3,0),(17,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(73,0),(3,0),(29,0),(23,0),(3,0),(53,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_5821 : safe 20936956235 20934028800 1 5821 48 :=
  scan_sound 20936956235 20934028800 1 5821 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(19,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(43,0),(71,0),(3,0),(0,0),(17,0),(3,0),(0,0),(5,0),(3,0),(19,0),(23,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_5917 : safe 20936956235 20934028800 1 5917 48 :=
  scan_sound 20936956235 20934028800 1 5917 [(61,0),(3,0),(31,0),(0,0),(3,0),(0,0),(7,0),(3,0),(17,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(19,0),(3,0),(11,0),(0,0),(3,0),(7,0),(59,0),(3,0),(67,0),(5,0),(3,0),(47,0),(7,0),(3,0),(5,0),(43,0),(3,0),(0,0),(31,0),(3,0),(0,0),(53,0),(3,0),(13,0),(5,0),(3,0),(7,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6013 : safe 20936956235 20934028800 1 6013 48 :=
  scan_sound 20936956235 20934028800 1 6013 [(7,0),(3,0),(11,0),(13,0),(3,0),(19,0),(5,0),(3,0),(0,0),(37,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(73,0),(11,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(59,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(17,0),(3,0),(31,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6109 : safe 20936956235 20934028800 1 6109 48 :=
  scan_sound 20936956235 20934028800 1 6109 [(41,0),(3,0),(0,0),(5,0),(3,0),(29,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(47,0),(3,0),(61,0),(0,0),(3,0),(7,0),(31,0),(3,0),(0,0),(5,0),(3,0),(37,0),(7,0),(3,0),(5,0),(23,0),(3,0),(41,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6205 : safe 20936956235 20934028800 1 6205 48 :=
  scan_sound 20936956235 20934028800 1 6205 [(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(23,0),(5,0),(3,0),(17,0),(79,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(61,0),(3,0),(0,0),(19,0),(3,0),(7,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6301 : safe 20936956235 20934028800 1 6301 48 :=
  scan_sound 20936956235 20934028800 1 6301 [(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(59,0),(3,0),(0,0),(71,0),(3,0),(0,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(23,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6397 : safe 20936956235 20934028800 1 6397 48 :=
  scan_sound 20936956235 20934028800 1 6397 [(0,0),(3,0),(37,0),(19,0),(3,0),(43,0),(13,0),(3,0),(11,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(59,0),(7,0),(3,0),(41,0),(47,0),(3,0),(17,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(7,0),(23,0),(3,0),(29,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6493 : safe 20936956235 20934028800 1 6493 48 :=
  scan_sound 20936956235 20934028800 1 6493 [(43,0),(3,0),(73,0),(67,0),(3,0),(7,0),(5,0),(3,0),(23,0),(17,0),(3,0),(5,0),(7,0),(3,0),(0,0),(11,0),(3,0),(61,0),(0,0),(3,0),(47,0),(5,0),(3,0),(13,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(79,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(29,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6589 : safe 20936956235 20934028800 1 6589 48 :=
  scan_sound 20936956235 20934028800 1 6589 [(11,0),(3,0),(19,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(11,0),(17,0),(3,0),(13,0),(0,0),(3,0),(37,0),(5,0),(3,0),(7,0),(19,0),(3,0),(5,0),(0,0),(3,0),(29,0),(7,0),(3,0),(17,0),(61,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(59,0),(3,0),(7,0),(0,0),(3,0),(11,0),(0,0),(3,0),(41,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6685 : safe 20936956235 20934028800 1 6685 48 :=
  scan_sound 20936956235 20934028800 1 6685 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(37,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(7,0),(3,0),(53,0),(0,0),(3,0),(0,0),(23,0),(3,0),(11,0),(5,0),(3,0),(17,0),(43,0),(3,0),(5,0),(29,0),(3,0),(0,0),(0,0),(3,0),(67,0),(7,0),(3,0),(13,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6781 : safe 20936956235 20934028800 1 6781 48 :=
  scan_sound 20936956235 20934028800 1 6781 [(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(41,0),(3,0),(13,0),(7,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6877 : safe 20936956235 20934028800 1 6877 48 :=
  scan_sound 20936956235 20934028800 1 6877 [(13,0),(3,0),(7,0),(0,0),(3,0),(71,0),(83,0),(3,0),(61,0),(5,0),(3,0),(0,0),(67,0),(3,0),(5,0),(0,0),(3,0),(0,0),(31,0),(3,0),(0,0),(11,0),(3,0),(7,0),(5,0),(3,0),(13,0),(29,0),(3,0),(5,0),(7,0),(3,0),(11,0),(53,0),(3,0),(0,0),(0,0),(3,0),(17,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_6973 : safe 20936956235 20934028800 1 6973 48 :=
  scan_sound 20936956235 20934028800 1 6973 [(19,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(29,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(47,0),(3,0),(7,0),(43,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(79,0),(13,0),(3,0),(31,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(23,0),(7,0),(3,0),(37,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_7069 : safe 20936956235 20934028800 1 7069 48 :=
  scan_sound 20936956235 20934028800 1 7069 [(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(73,0),(3,0),(5,0),(19,0),(3,0),(7,0),(41,0),(3,0),(47,0),(31,0),(3,0),(0,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(37,0),(3,0),(5,0),(7,0),(3,0),(20045747671553,0),(23,0),(3,0),(17,0),(19523484910537,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_7165 : safe 20936956235 20934028800 1 7165 48 :=
  scan_sound 20936956235 20934028800 1 7165 [(5,0),(3,0),(67,0),(71,0),(3,0),(5,0),(7644117617719,0),(3,0),(43,0),(11,0),(3,0),(14912103876149,0),(7,0),(3,0),(26939843900231,0),(5,0),(3,0),(23,0),(19,0),(3,0),(5,0),(6773861017849,0),(3,0),(18591915062093,0),(16926199531531,0),(3,0),(7,0),(95,0),(3,0),(31,0),(5,0),(3,0),(25983915094427,0),(7,0),(3,0),(5,0),(14890932942499,0),(3,0),(13,0),(24898508677741,0),(3,0),(16587698901089,0),(11,0),(3,0),(2015,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_7261 : safe 20936956235 20934028800 1 7261 48 :=
  scan_sound 20936956235 20934028800 1 7261 [(53,0),(3,0),(5,0),(13,0),(3,0),(11,0),(7,0),(3,0),(19,0),(29,0),(3,0),(6813264644501,0),(5,0),(3,0),(37,0),(23,0),(3,0),(5,0),(9265558624879,0),(3,0),(7,0),(67,0),(3,0),(4062530605229,0),(4982096910187,0),(3,0),(71,0),(5,0),(3,0),(13,0),(19460948838343,0),(3,0),(5,0),(17,0),(3,0),(65,0),(95,0),(3,0),(11,0),(41,0),(3,0),(7,0),(5,0),(3,0),(23373837278867,0),(20903166534793,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_7357 : safe 20936956235 20934028800 1 7357 48 :=
  scan_sound 20936956235 20934028800 1 7357 [(7,0),(3,0),(17,0),(37,0),(3,0),(53,0),(11705918838007,0),(3,0),(73,0),(5,0),(3,0),(47,0),(11,0),(3,0),(5,0),(83,0),(3,0),(19,0),(5994748939471,0),(3,0),(13,0),(7,0),(3,0),(11,0),(5,0),(3,0),(31,0),(17087519483413,0),(3,0),(5,0),(9362768773159,0),(3,0),(41,0),(13,0),(3,0),(7,0),(17,0),(3,0),(295,0),(5,0),(3,0),(43,0),(7,0),(3,0),(5,0),(11,0),(3,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_7453 : safe 20936956235 20934028800 1 7453 48 :=
  scan_sound 20936956235 20934028800 1 7453 [(29,0),(3,0),(15670384381199,0),(4509994980037,0),(3,0),(17,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(29221130991379,0),(3,0),(30578455613543,0),(7,0),(3,0),(65,0),(28182165804847,0),(3,0),(59,0),(5,0),(3,0),(17341626327917,0),(13,0),(3,0),(5,0),(3820132295029,0),(3,0),(7,0),(11,0),(3,0),(27613250812859,0),(73,0),(3,0),(95,0),(5,0),(3,0),(19970322463127,0),(17,0),(3,0),(5,0),(20947181636959,0),(3,0),(19084611851603,0),(19,0),(3,0),(3378231025949,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_7549 : safe 20936956235 20934028800 1 7549 48 :=
  scan_sound 20936956235 20934028800 1 7549 [(16176182146267,0),(3,0),(7,0),(5,0),(3,0),(29839034792537,0),(95,0),(3,0),(5,0),(7,0),(3,0),(67,0),(28323699204211,0),(3,0),(11770007511239,0),(11,0),(3,0),(10113452904881,0),(5,0),(3,0),(115,0),(65,0),(3,0),(5,0),(71,0),(3,0),(11,0),(25137767615701,0),(3,0),(27303203050889,0),(7,0),(3,0),(23,0),(5,0),(3,0),(19,0),(31793058894883,0),(3,0),(5,0),(29,0),(3,0),(13,0),(17,0),(3,0),(7,0),(15131604611497,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_7645 : safe 20936956235 20934028800 1 7645 48 :=
  scan_sound 20936956235 20934028800 1 7645 [(5,0),(3,0),(2576611093967,0),(7,0),(3,0),(5,0),(13,0),(3,0),(47,0),(79,0),(3,0),(11,0),(3835,0),(3,0),(17087012617511,0),(5,0),(3,0),(7,0),(115,0),(3,0),(5,0),(4805,0),(3,0),(14972177151533,0),(7,0),(3,0),(43,0),(25017041291317,0),(3,0),(3945999184361,0),(5,0),(3,0),(13,0),(11,0),(3,0),(5,0),(17488315037059,0),(3,0),(7,0),(9172066475341,0),(3,0),(115,0),(59,0),(3,0),(11,0),(5,0),(3,0),(71,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_7741 : safe 20936956235 20934028800 1 7741 48 :=
  scan_sound 20936956235 20934028800 1 7741 [(27092839793563,0),(3,0),(5,0),(61,0),(3,0),(23,0),(3586081736311,0),(3,0),(22653383447339,0),(2634033123937,0),(3,0),(7,0),(5,0),(3,0),(17,0),(19,0),(3,0),(5,0),(7,0),(3,0),(31,0),(43,0),(3,0),(13,0),(95,0),(3,0),(22285193949791,0),(5,0),(3,0),(11,0),(29,0),(3,0),(5,0),(37,0),(3,0),(73,0),(13,0),(3,0),(14830200244919,0),(7,0),(3,0),(789046955681,0),(5,0),(3,0),(22057956704627,0),(41,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_7837 : safe 20936956235 20934028800 1 7837 48 :=
  scan_sound 20936956235 20934028800 1 7837 [(17,0),(3,0),(28742178301583,0),(11,0),(3,0),(7,0),(47,0),(3,0),(29657827175051,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(27965221421149,0),(3,0),(17,0),(155,0),(3,0),(65,0),(22149503021977,0),(3,0),(22824513388781,0),(5,0),(3,0),(7,0),(13,0),(3,0),(5,0),(53,0),(3,0),(32075305699643,0),(7,0),(3,0),(16045700072069,0),(11,0),(3,0),(41,0),(5,0),(3,0),(31719543629057,0),(89,0),(3,0),(5,0),(23027609917129,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_7933 : safe 20936956235 20934028800 1 7933 48 :=
  scan_sound 20936956235 20934028800 1 7933 [(7405304870491,0),(3,0),(8627216563439,0),(17,0),(3,0),(13,0),(5,0),(3,0),(7461345817067,0),(858818840353,0),(3,0),(5,0),(73,0),(3,0),(19,0),(26205127059901,0),(3,0),(31,0),(13,0),(3,0),(7,0),(5,0),(3,0),(79,0),(23,0),(3,0),(5,0),(7,0),(3,0),(61,0),(859967421031,0),(3,0),(11,0),(19,0),(3,0),(53,0),(5,0),(3,0),(15648149914487,0),(12654092531053,0),(3,0),(5,0),(95,0),(3,0),(13,0),(71,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8029 : safe 20936956235 20934028800 1 8029 48 :=
  scan_sound 20936956235 20934028800 1 8029 [(7,0),(3,0),(29,0),(5,0),(3,0),(1206927856697,0),(11,0),(3,0),(5,0),(13,0),(3,0),(83,0),(7592276235091,0),(3,0),(7,0),(2015,0),(3,0),(11,0),(5,0),(3,0),(14972963547107,0),(7,0),(3,0),(5,0),(41,0),(3,0),(13769272842623,0),(59,0),(3,0),(1277509247849,0),(20178016347847,0),(3,0),(95,0),(5,0),(3,0),(7,0),(15076025209603,0),(3,0),(5,0),(11,0),(3,0),(845,0),(7,0),(3,0),(11553089176979,0),(23,0),(3,0),(13783631245661,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8125 : safe 20936956235 20934028800 1 8125 48 :=
  scan_sound 20936956235 20934028800 1 8125 [(5,0),(3,0),(11,0),(47,0),(3,0),(5,0),(79,0),(3,0),(7,0),(17,0),(3,0),(13791220725749,0),(29,0),(3,0),(31,0),(5,0),(3,0),(41,0),(31842242266063,0),(3,0),(5,0),(26014421771449,0),(3,0),(14291528730893,0),(11,0),(3,0),(13,0),(1926594816277,0),(3,0),(7,0),(5,0),(3,0),(19,0),(20769053758993,0),(3,0),(5,0),(7,0),(3,0),(59,0),(13,0),(3,0),(29,0),(9058677529087,0),(3,0),(43,0),(5,0),(3,0),(24577195463357,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8221 : safe 20936956235 20934028800 1 8221 48 :=
  scan_sound 20936956235 20934028800 1 8221 [(27225980185723,0),(3,0),(5,0),(19,0),(3,0),(30944769096953,0),(115,0),(3,0),(8803902240779,0),(7,0),(3,0),(23697150681941,0),(5,0),(3,0),(73,0),(37,0),(3,0),(5,0),(23,0),(3,0),(11,0),(27906867492121,0),(3,0),(7,0),(3222649284907,0),(3,0),(29571351623231,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(26165773500529,0),(3,0),(10279711254533,0),(65,0),(3,0),(26936876551319,0),(43,0),(3,0),(19,0),(5,0),(3,0),(7,0),(7055224350793,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8317 : safe 20936956235 20934028800 1 8317 48 :=
  scan_sound 20936956235 20934028800 1 8317 [(6639307129819,0),(3,0),(53,0),(7,0),(3,0),(11,0),(27246980614327,0),(3,0),(13,0),(5,0),(3,0),(31,0),(19,0),(3,0),(5,0),(17,0),(3,0),(7,0),(23591252246671,0),(3,0),(61,0),(13,0),(3,0),(18551752573901,0),(5,0),(3,0),(155,0),(11,0),(3,0),(5,0),(295,0),(3,0),(17,0),(83,0),(3,0),(32487762386789,0),(10719119827747,0),(3,0),(7,0),(5,0),(3,0),(37,0),(31,0),(3,0),(5,0),(7,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8413 : safe 20936956235 20934028800 1 8413 48 :=
  scan_sound 20936956235 20934028800 1 8413 [(47,0),(3,0),(19,0),(16389769319557,0),(3,0),(65,0),(5,0),(3,0),(1389984474827,0),(155,0),(3,0),(5,0),(11,0),(3,0),(23,0),(18262628266141,0),(3,0),(25057789830929,0),(7,0),(3,0),(79,0),(5,0),(3,0),(11,0),(5339508680683,0),(3,0),(5,0),(30996669791029,0),(3,0),(43,0),(37,0),(3,0),(7,0),(61,0),(3,0),(17,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(29,0),(3,0),(65,0),(11,0),(3,0),(47,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8509 : safe 20936956235 20934028800 1 8509 48 :=
  scan_sound 20936956235 20934028800 1 8509 [(67,0),(3,0),(28612060779311,0),(5,0),(3,0),(7,0),(1856356984183,0),(3,0),(5,0),(65,0),(3,0),(19,0),(7,0),(3,0),(18253712682119,0),(7559980403197,0),(3,0),(28103132844401,0),(5,0),(3,0),(83,0),(17,0),(3,0),(5,0),(43,0),(3,0),(7,0),(3930254976661,0),(3,0),(13,0),(11,0),(3,0),(33047124227291,0),(5,0),(3,0),(23,0),(10016596588003,0),(3,0),(5,0),(31,0),(3,0),(11,0),(13,0),(3,0),(12100723569779,0),(23968568288617,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8605 : safe 20936956235 20934028800 1 8605 48 :=
  scan_sound 20936956235 20934028800 1 8605 [(5,0),(3,0),(12065756300687,0),(79,0),(3,0),(5,0),(7,0),(3,0),(37,0),(1483173858241,0),(3,0),(10765283403989,0),(27921155726227,0),(3,0),(89,0),(5,0),(3,0),(53,0),(34297090545583,0),(3,0),(5,0),(115,0),(3,0),(41,0),(17,0),(3,0),(11,0),(7,0),(3,0),(95,0),(5,0),(3,0),(14826690690107,0),(13,0),(3,0),(5,0),(19342014588739,0),(3,0),(15860807370263,0),(19,0),(3,0),(7,0),(17962951866847,0),(3,0),(115,0),(5,0),(3,0),(28701319932317,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8701 : safe 20936956235 20934028800 1 8701 48 :=
  scan_sound 20936956235 20934028800 1 8701 [(7,0),(3,0),(5,0),(740236808869,0),(3,0),(31,0),(6674126593591,0),(3,0),(23,0),(7859822631457,0),(3,0),(11,0),(5,0),(3,0),(7,0),(295,0),(3,0),(5,0),(24579454488079,0),(3,0),(155,0),(7,0),(3,0),(724270709069,0),(13,0),(3,0),(10733664832031,0),(5,0),(3,0),(19,0),(65,0),(3,0),(5,0),(11,0),(3,0),(7,0),(31,0),(3,0),(67,0),(13511806752877,0),(3,0),(8631730722401,0),(5,0),(3,0),(11,0),(59,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8797 : safe 20936956235 20934028800 1 8797 48 :=
  scan_sound 20936956235 20934028800 1 8797 [(19,0),(3,0),(13,0),(155,0),(3,0),(19096708712249,0),(23,0),(3,0),(7,0),(5,0),(3,0),(22971343703957,0),(21758776594003,0),(3,0),(5,0),(7,0),(3,0),(115,0),(11,0),(3,0),(24472320502499,0),(65,0),(3,0),(37,0),(5,0),(3,0),(295,0),(53,0),(3,0),(5,0),(17,0),(3,0),(8699460137723,0),(501364893361,0),(3,0),(32313362416709,0),(7,0),(3,0),(19,0),(5,0),(3,0),(13,0),(83,0),(3,0),(5,0),(16570315991689,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8893 : safe 20936956235 20934028800 1 8893 48 :=
  scan_sound 20936956235 20934028800 1 8893 [(471613072411,0),(3,0),(7,0),(11,0),(3,0),(29,0),(5,0),(3,0),(59,0),(7,0),(3,0),(5,0),(37,0),(3,0),(11,0),(115,0),(3,0),(79,0),(95,0),(3,0),(1169714443331,0),(5,0),(3,0),(7,0),(30370101616843,0),(3,0),(5,0),(23,0),(3,0),(8614784563913,0),(7,0),(3,0),(13,0),(17,0),(3,0),(2777549018021,0),(5,0),(3,0),(1495,0),(13868056668973,0),(3,0),(5,0),(47,0),(3,0),(7,0),(13,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_8989 : safe 20936956235 20934028800 1 8989 48 :=
  scan_sound 20936956235 20934028800 1 8989 [(89,0),(3,0),(17,0),(5,0),(3,0),(31107998183417,0),(26242671260503,0),(3,0),(5,0),(21843014899009,0),(3,0),(34034532157013,0),(6995732704531,0),(3,0),(71,0),(29,0),(3,0),(7,0),(5,0),(3,0),(16486957329827,0),(11,0),(3,0),(5,0),(7,0),(3,0),(16364760561983,0),(95,0),(3,0),(83,0),(18729021317767,0),(3,0),(11,0),(5,0),(3,0),(5690837951237,0),(13,0),(3,0),(5,0),(23093357344909,0),(3,0),(47,0),(43,0),(3,0),(29,0),(7,0),(3,0),(31,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_9085 : safe 20936956235 20934028800 1 9085 48 :=
  scan_sound 20936956235 20934028800 1 9085 [(5,0),(3,0),(61,0),(397407799333,0),(3,0),(5,0),(11,0),(3,0),(19,0),(10811824260001,0),(3,0),(7,0),(12446293596787,0),(3,0),(13,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(16627398586489,0),(3,0),(23,0),(2061567689611,0),(3,0),(18259629735839,0),(13,0),(3,0),(41,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(95,0),(3,0),(9425775076343,0),(7,0),(3,0),(89,0),(53,0),(3,0),(23204267722931,0),(5,0),(3,0),(67,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_9181 : safe 20936956235 20934028800 1 9181 48 :=
  scan_sound 20936956235 20934028800 1 9181 [(253705316923,0),(3,0),(5,0),(29725845778309,0),(3,0),(7,0),(29,0),(3,0),(17,0),(115,0),(3,0),(3835,0),(5,0),(3,0),(13306344059687,0),(61,0),(3,0),(5,0),(13,0),(3,0),(32597403290723,0),(23,0),(3,0),(13120919020589,0),(11,0),(3,0),(7,0),(5,0),(3,0),(34224677509097,0),(16728088808263,0),(3,0),(5,0),(7,0),(3,0),(11,0),(19,0),(3,0),(22692675126359,0),(47,0),(3,0),(59,0),(5,0),(3,0),(13,0),(73,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_9277 : safe 20936956235 20934028800 1 9277 48 :=
  scan_sound 20936956235 20934028800 1 9277 [(21648209072539,0),(3,0),(65,0),(20084263491301,0),(3,0),(37,0),(7,0),(3,0),(15098394443051,0),(5,0),(3,0),(17,0),(71,0),(3,0),(5,0),(41,0),(3,0),(30784164725873,0),(67,0),(3,0),(7,0),(24218956192057,0),(3,0),(5878719637901,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(115,0),(3,0),(2567270522843,0),(28109001908881,0),(3,0),(13,0),(21431119600867,0),(3,0),(47,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(17,0),(3,0),(9067403998013,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_9373 : safe 20936956235 20934028800 1 9373 48 :=
  scan_sound 20936956235 20934028800 1 9373 [(7,0),(3,0),(9339412755599,0),(83,0),(3,0),(11,0),(5,0),(3,0),(41,0),(4280193892033,0),(3,0),(5,0),(5572222531219,0),(3,0),(7,0),(9823767090781,0),(3,0),(23,0),(97,0),(3,0),(2609441462051,0),(5,0),(3,0),(30279187934957,0),(20597807748523,0),(3,0),(5,0),(11,0),(3,0),(7023096285353,0),(5392396084231,0),(3,0),(65,0),(295,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(95,0),(845,0),(3,0),(23874804309149,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_9469 : safe 20936956235 20934028800 1 9469 48 :=
  scan_sound 20936956235 20934028800 1 9469 [(17,0),(3,0),(32572040336111,0),(5,0),(3,0),(17127466389977,0),(19,0),(3,0),(5,0),(53,0),(3,0),(32299016851253,0),(11,0),(3,0),(32623951746119,0),(7,0),(3,0),(13,0),(5,0),(3,0),(37,0),(23196200522233,0),(3,0),(5,0),(31,0),(3,0),(115,0),(89,0),(3,0),(7,0),(13,0),(3,0),(34764483703451,0),(5,0),(3,0),(23016185575397,0),(7,0),(3,0),(5,0),(155,0),(3,0),(21715681659233,0),(41,0),(3,0),(19,0),(11,0),(3,0),(73,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_9565 : safe 20936956235 20934028800 1 9565 48 :=
  scan_sound 20936956235 20934028800 1 9565 [(5,0),(3,0),(7,0),(17,0),(3,0),(5,0),(61,0),(3,0),(11,0),(7,0),(3,0),(37379018119829,0),(43,0),(3,0),(53,0),(5,0),(3,0),(29,0),(1726397569903,0),(3,0),(5,0),(13,0),(3,0),(7,0),(2185,0),(3,0),(59,0),(65,0),(3,0),(34316665231721,0),(5,0),(3,0),(27254286879227,0),(26737626470833,0),(3,0),(5,0),(23,0),(3,0),(31,0),(7935839779021,0),(3,0),(11,0),(4534536471967,0),(3,0),(7,0),(5,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_9661 : safe 20936956235 20934028800 1 9661 48 :=
  scan_sound 20936956235 20934028800 1 9661 [(22014191516443,0),(3,0),(5,0),(7,0),(3,0),(19,0),(17,0),(3,0),(38618437595819,0),(13807624913377,0),(3,0),(23,0),(5,0),(3,0),(95,0),(11,0),(3,0),(5,0),(65,0),(3,0),(89,0),(31,0),(3,0),(17,0),(7,0),(3,0),(11,0),(5,0),(3,0),(23820653440457,0),(8877538864423,0),(3,0),(5,0),(71,0),(3,0),(37,0),(155,0),(3,0),(7,0),(7651583114797,0),(3,0),(20363106057761,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_9757 : safe 20936956235 20934028800 1 9757 48 :=
  scan_sound 20936956235 20934028800 1 9757 [(11,0),(3,0),(43,0),(13,0),(3,0),(22841757094649,0),(4008060766807,0),(3,0),(29,0),(5,0),(3,0),(7,0),(28212549602323,0),(3,0),(5,0),(22283210148829,0),(3,0),(8453800742993,0),(7,0),(3,0),(97,0),(41,0),(3,0),(95,0),(5,0),(3,0),(17,0),(31864761473653,0),(3,0),(5,0),(17896778846599,0),(3,0),(7,0),(11,0),(3,0),(31,0),(23808266252227,0),(3,0),(38854976811671,0),(5,0),(3,0),(2808388564097,0),(13,0),(3,0),(5,0),(43,0),(3,0),(16544312123933,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_9853 : safe 20936956235 20934028800 1 9853 48 :=
  scan_sound 20936956235 20934028800 1 9853 [(59,0),(3,0),(155,0),(1435709356837,0),(3,0),(7,0),(5,0),(3,0),(71,0),(35705305790113,0),(3,0),(5,0),(7,0),(3,0),(41,0),(7026683301181,0),(3,0),(9523895839409,0),(11,0),(3,0),(13,0),(5,0),(3,0),(19,0),(35758099198603,0),(3,0),(5,0),(2721388017109,0),(3,0),(11,0),(23,0),(3,0),(47,0),(7,0),(3,0),(6800136019301,0),(5,0),(3,0),(30808311201527,0),(65,0),(3,0),(5,0),(19,0),(3,0),(12634488263603,0),(61,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_9949 : safe 20936956235 20934028800 1 9949 48 :=
  scan_sound 20936956235 20934028800 1 9949 [(12274039371067,0),(3,0),(37,0),(5,0),(3,0),(23,0),(7,0),(3,0),(5,0),(28087395618049,0),(3,0),(13,0),(78289221331,0),(3,0),(11,0),(17,0),(3,0),(67,0),(5,0),(3,0),(7,0),(97,0),(3,0),(5,0),(13,0),(3,0),(73,0),(7,0),(3,0),(1188109564649,0),(65,0),(3,0),(17,0),(5,0),(3,0),(43,0),(11,0),(3,0),(5,0),(37,0),(3,0),(7,0),(79,0),(3,0),(15420825898259,0),(3864355180297,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_10045 : safe 20936956235 20934028800 1 10045 48 :=
  scan_sound 20936956235 20934028800 1 10045 [(5,0),(3,0),(13,0),(19,0),(3,0),(5,0),(89,0),(3,0),(65,0),(29,0),(3,0),(5292331035509,0),(95,0),(3,0),(7,0),(5,0),(3,0),(7910640056177,0),(17,0),(3,0),(5,0),(7,0),(3,0),(38958316577933,0),(16435139236171,0),(3,0),(23,0),(29339288020117,0),(3,0),(14557425188681,0),(5,0),(3,0),(11,0),(31302299620753,0),(3,0),(5,0),(67,0),(3,0),(29,0),(53,0),(3,0),(13,0),(7,0),(3,0),(32764162479731,0),(5,0),(3,0),(845,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_10141 : safe 20936956235 20934028800 1 10141 48 :=
  scan_sound 20936956235 20934028800 1 10141 [(8722282503163,0),(3,0),(5,0),(73,0),(3,0),(1596955804793,0),(11,0),(3,0),(7,0),(20356587327937,0),(3,0),(23304256644821,0),(5,0),(3,0),(29682710207207,0),(7,0),(3,0),(5,0),(25670759365039,0),(3,0),(15711940612643,0),(17,0),(3,0),(61,0),(23,0),(3,0),(18352513071551,0),(5,0),(3,0),(7,0),(101,0),(3,0),(5,0),(59,0),(3,0),(115,0),(7,0),(3,0),(17,0),(11,0),(3,0),(38602726489601,0),(5,0),(3,0),(53,0),(13,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_10237 : safe 20936956235 20934028800 1 10237 48 :=
  scan_sound 20936956235 20934028800 1 10237 [(29,0),(3,0),(7,0),(65,0),(3,0),(19291391091929,0),(37,0),(3,0),(12393999187691,0),(5,0),(3,0),(95,0),(31,0),(3,0),(5,0),(9202810892989,0),(3,0),(24485867398193,0),(23446885574671,0),(3,0),(43,0),(19,0),(3,0),(7,0),(5,0),(3,0),(21315837270047,0),(41,0),(3,0),(5,0),(7,0),(3,0),(40580921680283,0),(115,0),(3,0),(11,0),(13,0),(3,0),(23320423422071,0),(5,0),(3,0),(17,0),(65,0),(3,0),(5,0),(23,0),(3,0),(37554110679293,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_10333 : safe 20936956235 20934028800 1 10333 48 :=
  scan_sound 20936956235 20934028800 1 10333 [(33488652486331,0),(3,0),(1873617433679,0),(7,0),(3,0),(17631180049721,0),(5,0),(3,0),(79,0),(11,0),(3,0),(5,0),(4053603915859,0),(3,0),(13,0),(43,0),(3,0),(7,0),(4896421674607,0),(3,0),(11,0),(5,0),(3,0),(97,0),(7,0),(3,0),(5,0),(13,0),(3,0),(3062012177513,0),(19,0),(3,0),(37,0),(65,0),(3,0),(101,0),(5,0),(3,0),(7,0),(29,0),(3,0),(5,0),(11,0),(3,0),(17,0),(7,0),(3,0),(21567878130269,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_10429 : safe 20936956235 20934028800 1 10429 48 :=
  scan_sound 20936956235 20934028800 1 10429 [(37161230195227,0),(3,0),(17850966432431,0),(5,0),(3,0),(11,0),(53,0),(3,0),(5,0),(31,0),(3,0),(7,0),(9762335482291,0),(3,0),(37316971896839,0),(5271979642237,0),(3,0),(1228486144241,0),(5,0),(3,0),(19,0),(37,0),(3,0),(5,0),(26195,0),(3,0),(47,0),(11,0),(3,0),(2185,0),(17,0),(3,0),(7,0),(5,0),(3,0),(22567292778917,0),(295,0),(3,0),(5,0),(7,0),(3,0),(23,0),(12911884136191,0),(3,0),(13,0),(67,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_10525 : safe 20936956235 20934028800 1 10525 48 :=
  scan_sound 20936956235 20934028800 1 10525 [(5,0),(3,0),(65,0),(9420754843333,0),(3,0),(5,0),(41,0),(3,0),(83,0),(13,0),(3,0),(53,0),(7,0),(3,0),(61,0),(5,0),(3,0),(6492620915537,0),(59,0),(3,0),(5,0),(10223127105049,0),(3,0),(11,0),(97,0),(3,0),(7,0),(71,0),(3,0),(19,0),(5,0),(3,0),(19623935983547,0),(7,0),(3,0),(5,0),(40372860035779,0),(3,0),(2945,0),(23,0),(3,0),(65,0),(103,0),(3,0),(37814314176851,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_10621 : safe 20936956235 20934028800 1 10621 48 :=
  scan_sound 20936956235 20934028800 1 10621 [(13,0),(3,0),(5,0),(9773332925989,0),(3,0),(36856782104153,0),(7,0),(3,0),(11,0),(95,0),(3,0),(29,0),(5,0),(3,0),(23,0),(43437672824893,0),(3,0),(5,0),(41889795620239,0),(3,0),(7,0),(155,0),(3,0),(14436670465229,0),(47,0),(3,0),(13,0),(5,0),(3,0),(59,0),(11,0),(3,0),(5,0),(1687235890129,0),(3,0),(41700192755813,0),(17,0),(3,0),(19,0),(13,0),(3,0),(7,0),(5,0),(3,0),(15123352094387,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_10717 : safe 20936956235 20934028800 1 10717 48 :=
  scan_sound 20936956235 20934028800 1 10717 [(7,0),(3,0),(71,0),(38664954586501,0),(3,0),(17,0),(29635598626327,0),(3,0),(37868346025931,0),(5,0),(3,0),(14710864837397,0),(23,0),(3,0),(5,0),(11,0),(3,0),(13,0),(95,0),(3,0),(31,0),(7,0),(3,0),(47,0),(5,0),(3,0),(11,0),(22197641630773,0),(3,0),(5,0),(13,0),(3,0),(7582155507323,0),(41,0),(3,0),(7,0),(65,0),(3,0),(43,0),(5,0),(3,0),(33365588094017,0),(7,0),(3,0),(5,0),(101,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_10813 : safe 20936956235 20934028800 1 10813 48 :=
  scan_sound 20936956235 20934028800 1 10813 [(11,0),(3,0),(29,0),(31,0),(3,0),(79,0),(5,0),(3,0),(7,0),(42596581695073,0),(3,0),(5,0),(29290647947059,0),(3,0),(37,0),(7,0),(3,0),(6349693119089,0),(19,0),(3,0),(40635402058691,0),(5,0),(3,0),(10119916081037,0),(39206612021323,0),(3,0),(5,0),(1235,0),(3,0),(7,0),(83,0),(3,0),(73,0),(11,0),(3,0),(22447488665381,0),(5,0),(3,0),(5243476273847,0),(25542099054253,0),(3,0),(5,0),(17,0),(3,0),(11,0),(34480422309481,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_10909 : safe 20936956235 20934028800 1 10909 48 :=
  scan_sound 20936956235 20934028800 1 10909 [(37671337473787,0),(3,0),(7,0),(5,0),(3,0),(61,0),(67,0),(3,0),(5,0),(7,0),(3,0),(17,0),(13,0),(3,0),(43698953639399,0),(36066113711197,0),(3,0),(31,0),(5,0),(3,0),(17817685324067,0),(47,0),(3,0),(5,0),(21117184246699,0),(3,0),(97,0),(19,0),(3,0),(11,0),(7,0),(3,0),(9145,0),(5,0),(3,0),(33468742342277,0),(79,0),(3,0),(5,0),(14789655069709,0),(3,0),(29,0),(115,0),(3,0),(7,0),(17,0),(3,0),(22253426819741,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11005 : safe 20936956235 20934028800 1 11005 48 :=
  scan_sound 20936956235 20934028800 1 11005 [(5,0),(3,0),(101,0),(7,0),(3,0),(5,0),(23,0),(3,0),(103,0),(73,0),(3,0),(35094056269109,0),(41,0),(3,0),(11,0),(5,0),(3,0),(7,0),(61,0),(3,0),(5,0),(27791262980089,0),(3,0),(43,0),(7,0),(3,0),(95,0),(29358938046037,0),(3,0),(13,0),(5,0),(3,0),(39000187364507,0),(32802152949073,0),(3,0),(5,0),(11,0),(3,0),(7,0),(44454153967981,0),(3,0),(9718200946529,0),(13,0),(3,0),(20584291988531,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11101 : safe 20936956235 20934028800 1 11101 48 :=
  scan_sound 20936956235 20934028800 1 11101 [(17,0),(3,0),(5,0),(29,0),(3,0),(41,0),(29533625906071,0),(3,0),(17969230809419,0),(10633649744257,0),(3,0),(7,0),(5,0),(3,0),(31,0),(115,0),(3,0),(5,0),(7,0),(3,0),(13,0),(11,0),(3,0),(71,0),(46334442191467,0),(3,0),(19,0),(5,0),(3,0),(155,0),(36378859820743,0),(3,0),(5,0),(13,0),(3,0),(95,0),(34845200174851,0),(3,0),(115,0),(7,0),(3,0),(53,0),(5,0),(3,0),(67,0),(19,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11197 : safe 20936956235 20934028800 1 11197 48 :=
  scan_sound 20936956235 20934028800 1 11197 [(5061359994139,0),(3,0),(23,0),(17,0),(3,0),(7,0),(11,0),(3,0),(29127886392491,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(103,0),(3,0),(11,0),(47,0),(3,0),(17,0),(42428527603897,0),(3,0),(7227451364621,0),(5,0),(3,0),(7,0),(2448188230933,0),(3,0),(5,0),(65,0),(3,0),(21990498633563,0),(7,0),(3,0),(19,0),(59,0),(3,0),(22950782442551,0),(5,0),(3,0),(46358536684577,0),(29,0),(3,0),(5,0),(26887332544489,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11293 : safe 20936956235 20934028800 1 11293 48 :=
  scan_sound 20936956235 20934028800 1 11293 [(23,0),(3,0),(11,0),(31534453848517,0),(3,0),(89,0),(5,0),(3,0),(43,0),(25101914336833,0),(3,0),(5,0),(11122060439059,0),(3,0),(45790306297703,0),(13,0),(3,0),(47,0),(22027320404527,0),(3,0),(7,0),(5,0),(3,0),(17,0),(11,0),(3,0),(5,0),(7,0),(3,0),(22696772309033,0),(26583325110151,0),(3,0),(41,0),(37,0),(3,0),(11,0),(5,0),(3,0),(18070899398807,0),(83,0),(3,0),(5,0),(31,0),(3,0),(19,0),(8005795488841,0),(3,0),(59,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11389 : safe 20936956235 20934028800 1 11389 48 :=
  scan_sound 20936956235 20934028800 1 11389 [(7,0),(3,0),(33008022325871,0),(5,0),(3,0),(95,0),(13,0),(3,0),(5,0),(11,0),(3,0),(29413190482613,0),(101,0),(3,0),(7,0),(19,0),(3,0),(18647081160881,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(95,0),(3,0),(17,0),(13087309190101,0),(3,0),(24561730655369,0),(107,0),(3,0),(13,0),(5,0),(3,0),(7,0),(73,0),(3,0),(5,0),(770437054189,0),(3,0),(26232521627873,0),(7,0),(3,0),(23,0),(13,0),(3,0),(4343729654141,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11485 : safe 20936956235 20934028800 1 11485 48 :=
  scan_sound 20936956235 20934028800 1 11485 [(5,0),(3,0),(19652702781647,0),(845,0),(3,0),(5,0),(24249005716759,0),(3,0),(7,0),(20728402318081,0),(3,0),(37,0),(17,0),(3,0),(29,0),(5,0),(3,0),(7451924509457,0),(41,0),(3,0),(5,0),(13551322536409,0),(3,0),(13,0),(19,0),(3,0),(83,0),(11,0),(3,0),(7,0),(5,0),(3,0),(43209995174267,0),(95,0),(3,0),(5,0),(7,0),(3,0),(11,0),(31,0),(3,0),(43,0),(23,0),(3,0),(71,0),(5,0),(3,0),(23731265389277,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11581 : safe 20936956235 20934028800 1 11581 48 :=
  scan_sound 20936956235 20934028800 1 11581 [(37,0),(3,0),(5,0),(22677154072549,0),(3,0),(67,0),(155,0),(3,0),(7565850605099,0),(7,0),(3,0),(41,0),(5,0),(3,0),(13,0),(17,0),(3,0),(5,0),(27791405917519,0),(3,0),(65,0),(59,0),(3,0),(7,0),(29,0),(3,0),(27730753679711,0),(5,0),(3,0),(103,0),(7,0),(3,0),(5,0),(19,0),(3,0),(61,0),(43,0),(3,0),(1024652723639,0),(89,0),(3,0),(107,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11677 : safe 20936956235 20934028800 1 11677 48 :=
  scan_sound 20936956235 20934028800 1 11677 [(27603487916539,0),(3,0),(295,0),(7,0),(3,0),(13,0),(13674492108247,0),(3,0),(11,0),(5,0),(3,0),(65,0),(29449099845523,0),(3,0),(5,0),(23,0),(3,0),(7,0),(13,0),(3,0),(155,0),(45098345788057,0),(3,0),(19,0),(5,0),(3,0),(37,0),(15948314924533,0),(3,0),(5,0),(11,0),(3,0),(59,0),(32951856825841,0),(3,0),(17,0),(31,0),(3,0),(7,0),(5,0),(3,0),(11,0),(19,0),(3,0),(5,0),(7,0),(3,0),(79,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11773 : safe 20936956235 20934028800 1 11773 48 :=
  scan_sound 20936956235 20934028800 1 11773 [(61,0),(3,0),(65,0),(2945,0),(3,0),(36166951197401,0),(5,0),(3,0),(35517199040747,0),(13,0),(3,0),(5,0),(47,0),(3,0),(4164885595463,0),(11,0),(3,0),(36346307054129,0),(7,0),(3,0),(24943285167491,0),(5,0),(3,0),(53,0),(115,0),(3,0),(5,0),(8371302515029,0),(3,0),(23972459124233,0),(28944450563431,0),(3,0),(7,0),(1865703970897,0),(3,0),(13,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(71,0),(3,0),(29,0),(19555258380841,0),(3,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11869 : safe 20936956235 20934028800 1 11869 48 :=
  scan_sound 20936956235 20934028800 1 11869 [(11,0),(3,0),(31,0),(5,0),(3,0),(7,0),(109,0),(3,0),(5,0),(29393473346689,0),(3,0),(11,0),(7,0),(3,0),(44361693864359,0),(73,0),(3,0),(155,0),(5,0),(3,0),(1295303785187,0),(43,0),(3,0),(5,0),(17,0),(3,0),(7,0),(29214332267701,0),(3,0),(42356159558249,0),(79,0),(3,0),(65,0),(5,0),(3,0),(32835350294597,0),(33965257300483,0),(3,0),(5,0),(13,0),(3,0),(17,0),(12818332452511,0),(3,0),(11,0),(1495,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_11965 : safe 20936956235 20934028800 1 11965 48 :=
  scan_sound 20936956235 20934028800 1 11965 [(5,0),(3,0),(95,0),(13623752437093,0),(3,0),(5,0),(7,0),(3,0),(19912271182763,0),(23,0),(3,0),(27557383479029,0),(19,0),(3,0),(67,0),(5,0),(3,0),(13,0),(11,0),(3,0),(5,0),(95,0),(3,0),(65,0),(41,0),(3,0),(61,0),(7,0),(3,0),(11,0),(5,0),(3,0),(23,0),(53,0),(3,0),(5,0),(65,0),(3,0),(44042432789303,0),(38675995399981,0),(3,0),(7,0),(48925925696767,0),(3,0),(17,0),(5,0),(3,0),(31,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_12061 : safe 20936956235 20934028800 1 12061 48 :=
  scan_sound 20936956235 20934028800 1 12061 [(7,0),(3,0),(5,0),(11,0),(3,0),(38618593213433,0),(15111074093911,0),(3,0),(13,0),(47,0),(3,0),(43,0),(5,0),(3,0),(7,0),(107,0),(3,0),(5,0),(115,0),(3,0),(17775378622883,0),(7,0),(3,0),(23881896060269,0),(10256262534187,0),(3,0),(46719868122431,0),(5,0),(3,0),(37499655734057,0),(17,0),(3,0),(5,0),(67,0),(3,0),(7,0),(11,0),(3,0),(53,0),(61,0),(3,0),(115,0),(5,0),(3,0),(39012089328467,0),(29,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_12157 : safe 20936956235 20934028800 1 12157 48 :=
  scan_sound 20936956235 20934028800 1 12157 [(22690875266779,0),(3,0),(13088863523183,0),(41506744648741,0),(3,0),(23,0),(43,0),(3,0),(7,0),(5,0),(3,0),(19,0),(13,0),(3,0),(5,0),(7,0),(3,0),(73,0),(89,0),(3,0),(95,0),(11,0),(3,0),(36104691299021,0),(5,0),(3,0),(29,0),(48172734062293,0),(3,0),(5,0),(19,0),(3,0),(11,0),(17,0),(3,0),(23806782770789,0),(7,0),(3,0),(13,0),(5,0),(3,0),(38257791126497,0),(32624099240383,0),(3,0),(5,0),(37,0),(3,0),(47937726901373,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_12253 : safe 20936956235 20934028800 1 12253 48 :=
  scan_sound 20936956235 20934028800 1 12253 [(44369703414331,0),(3,0),(7,0),(13,0),(3,0),(7620781802681,0),(5,0),(3,0),(18493518415307,0),(7,0),(3,0),(5,0),(44703031343059,0),(3,0),(115,0),(71,0),(3,0),(11,0),(17080292811247,0),(3,0),(19,0),(5,0),(3,0),(7,0),(26578457476843,0),(3,0),(5,0),(31,0),(3,0),(13,0),(7,0),(3,0),(109,0),(97,0),(3,0),(65,0),(5,0),(3,0),(22871416355927,0),(11,0),(3,0),(5,0),(13,0),(3,0),(7,0),(7605298051081,0),(3,0),(25400960064989,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_12349 : safe 20936956235 20934028800 1 12349 48 :=
  scan_sound 20936956235 20934028800 1 12349 [(53,0),(3,0),(11,0),(5,0),(3,0),(17,0),(47,0),(3,0),(5,0),(83,0),(3,0),(89,0),(115,0),(3,0),(32115991265159,0),(42725338958077,0),(3,0),(7,0),(5,0),(3,0),(13,0),(49051749074233,0),(3,0),(5,0),(7,0),(3,0),(65,0),(79,0),(3,0),(19,0),(22742664600487,0),(3,0),(2312678934491,0),(5,0),(3,0),(11,0),(43990760186083,0),(3,0),(5,0),(17,0),(3,0),(31,0),(37923371810431,0),(3,0),(8315573734259,0),(7,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_12445 : safe 20936956235 20934028800 1 12445 48 :=
  scan_sound 20936956235 20934028800 1 12445 [(5,0),(3,0),(59,0),(37557700033093,0),(3,0),(5,0),(38997192572119,0),(3,0),(17,0),(11,0),(3,0),(7,0),(37,0),(3,0),(17325702260711,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(29588969211289,0),(3,0),(51531366673133,0),(13,0),(3,0),(39219978659519,0),(29,0),(3,0),(8189333619881,0),(5,0),(3,0),(7,0),(115,0),(3,0),(5,0),(28788713713219,0),(3,0),(19,0),(7,0),(3,0),(44740041733889,0),(11,0),(3,0),(83,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_12541 : safe 20936956235 20934028800 1 12541 48 :=
  scan_sound 20936956235 20934028800 1 12541 [(8342276232283,0),(3,0),(5,0),(7628668244389,0),(3,0),(7,0),(30053324487991,0),(3,0),(29,0),(19,0),(3,0),(17,0),(5,0),(3,0),(41152885441607,0),(13,0),(3,0),(5,0),(95,0),(3,0),(23,0),(65,0),(3,0),(41,0),(39945448545547,0),(3,0),(7,0),(5,0),(3,0),(43,0),(22247300106343,0),(3,0),(5,0),(7,0),(3,0),(15492467287013,0),(16107158416291,0),(3,0),(11,0),(17759235426157,0),(3,0),(13,0),(5,0),(3,0),(73,0),(17,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_12637 : safe 20936956235 20934028800 1 12637 48 :=
  scan_sound 20936956235 20934028800 1 12637 [(12061850933179,0),(3,0),(13978459496783,0),(47,0),(3,0),(155,0),(7,0),(3,0),(95,0),(5,0),(3,0),(32408918527637,0),(11,0),(3,0),(5,0),(53,0),(3,0),(39546757627793,0),(19,0),(3,0),(7,0),(31,0),(3,0),(11,0),(5,0),(3,0),(35836482814847,0),(7,0),(3,0),(5,0),(49933351603399,0),(3,0),(13,0),(9468754879921,0),(3,0),(97,0),(71,0),(3,0),(65,0),(5,0),(3,0),(7,0),(3626833395103,0),(3,0),(5,0),(11,0),(3,0),(29,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_12733 : safe 20936956235 20934028800 1 12733 48 :=
  scan_sound 20936956235 20934028800 1 12733 [(7,0),(3,0),(47,0),(65,0),(3,0),(295,0),(5,0),(3,0),(11,0),(41,0),(3,0),(5,0),(22195198753459,0),(3,0),(7,0),(44843422762621,0),(3,0),(17,0),(113,0),(3,0),(53,0),(5,0),(3,0),(13,0),(43044975369163,0),(3,0),(5,0),(19,0),(3,0),(65,0),(11,0),(3,0),(67,0),(50153620736017,0),(3,0),(7,0),(5,0),(3,0),(35569569874487,0),(23,0),(3,0),(5,0),(7,0),(3,0),(826622428403,0),(48206291019241,0),(3,0),(101,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_12829 : safe 20936956235 20934028800 1 12829 48 :=
  scan_sound 20936956235 20934028800 1 12829 [(9382934716027,0),(3,0),(41,0),(5,0),(3,0),(37,0),(27314202835543,0),(3,0),(5,0),(29,0),(3,0),(71,0),(43039463980051,0),(3,0),(13,0),(7,0),(3,0),(19,0),(5,0),(3,0),(17,0),(61,0),(3,0),(5,0),(79,0),(3,0),(11,0),(13,0),(3,0),(7,0),(46970726701447,0),(3,0),(51792460110011,0),(5,0),(3,0),(27706578227717,0),(7,0),(3,0),(5,0),(20166655606669,0),(3,0),(53708272124033,0),(37,0),(3,0),(41507271261779,0),(95,0),(3,0),(27148456822301,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_12925 : safe 20936956235 20934028800 1 12925 48 :=
  scan_sound 20936956235 20934028800 1 12925 [(5,0),(3,0),(7,0),(67,0),(3,0),(5,0),(17,0),(3,0),(49589406602603,0),(7,0),(3,0),(11,0),(23,0),(3,0),(42439350675911,0),(5,0),(3,0),(17721621378737,0),(13,0),(3,0),(5,0),(38509088456569,0),(3,0),(7,0),(65,0),(3,0),(19,0),(295,0),(3,0),(46471777196681,0),(5,0),(3,0),(31,0),(11,0),(3,0),(5,0),(41,0),(3,0),(25310399013623,0),(7943356601581,0),(3,0),(591576456929,0),(37955844202687,0),(3,0),(7,0),(5,0),(3,0),(47,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13021 : safe 20936956235 20934028800 1 13021 48 :=
  scan_sound 20936956235 20934028800 1 13021 [(29,0),(3,0),(5,0),(7,0),(3,0),(83,0),(95,0),(3,0),(43947382465739,0),(13,0),(3,0),(7353732684821,0),(5,0),(3,0),(884586633767,0),(31,0),(3,0),(5,0),(11,0),(3,0),(37,0),(115,0),(3,0),(73,0),(7,0),(3,0),(17,0),(5,0),(3,0),(11,0),(103,0),(3,0),(5,0),(23,0),(3,0),(13,0),(49530767045251,0),(3,0),(7,0),(4776946711117,0),(3,0),(65,0),(5,0),(3,0),(2185,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13117 : safe 20936956235 20934028800 1 13117 48 :=
  scan_sound 20936956235 20934028800 1 13117 [(13,0),(3,0),(43022621527343,0),(11,0),(3,0),(8517463066649,0),(19,0),(3,0),(23,0),(5,0),(3,0),(7,0),(17,0),(3,0),(5,0),(95,0),(3,0),(30914165687153,0),(7,0),(3,0),(59,0),(39264034785337,0),(3,0),(28504635422861,0),(5,0),(3,0),(13,0),(14547488282773,0),(3,0),(5,0),(45224042312359,0),(3,0),(7,0),(30739274916241,0),(3,0),(39125921585189,0),(11,0),(3,0),(79,0),(5,0),(3,0),(67,0),(43,0),(3,0),(5,0),(47,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13213 : safe 20936956235 20934028800 1 13213 48 :=
  scan_sound 20936956235 20934028800 1 13213 [(73,0),(3,0),(14815006784399,0),(27576527250757,0),(3,0),(7,0),(5,0),(3,0),(40133515295627,0),(101,0),(3,0),(5,0),(7,0),(3,0),(13805881943783,0),(17,0),(3,0),(13,0),(38187937013167,0),(3,0),(29,0),(5,0),(3,0),(65,0),(89,0),(3,0),(5,0),(155,0),(3,0),(23,0),(13,0),(3,0),(11,0),(7,0),(3,0),(37,0),(5,0),(3,0),(97,0),(6291872052493,0),(3,0),(5,0),(20942861320159,0),(3,0),(47,0),(53,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13309 : safe 20936956235 20934028800 1 13309 48 :=
  scan_sound 20936956235 20934028800 1 13309 [(55076008624987,0),(3,0),(26578982506991,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(52271584562209,0),(3,0),(34880944750133,0),(67,0),(3,0),(1235,0),(115,0),(3,0),(11,0),(5,0),(3,0),(7,0),(13,0),(3,0),(5,0),(19,0),(3,0),(31,0),(7,0),(3,0),(35311043517449,0),(29,0),(3,0),(43,0),(5,0),(3,0),(17,0),(29996322608803,0),(3,0),(5,0),(11,0),(3,0),(7,0),(59,0),(3,0),(37178225570099,0),(1769225394217,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13405 : safe 20936956235 20934028800 1 13405 48 :=
  scan_sound 20936956235 20934028800 1 13405 [(5,0),(3,0),(11,0),(34944263287813,0),(3,0),(5,0),(36122660256919,0),(3,0),(45660396896843,0),(31,0),(3,0),(29,0),(13,0),(3,0),(7,0),(5,0),(3,0),(89,0),(65,0),(3,0),(5,0),(7,0),(3,0),(5605,0),(11,0),(3,0),(25249584036479,0),(43,0),(3,0),(52697366276201,0),(5,0),(3,0),(37192455699707,0),(19,0),(3,0),(5,0),(115,0),(3,0),(13,0),(97,0),(3,0),(19338071174849,0),(7,0),(3,0),(103,0),(5,0),(3,0),(16215812109917,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13501 : safe 20936956235 20934028800 1 13501 48 :=
  scan_sound 20936956235 20934028800 1 13501 [(23,0),(3,0),(5,0),(13,0),(3,0),(59,0),(46498408679671,0),(3,0),(7,0),(11,0),(3,0),(115,0),(5,0),(3,0),(83,0),(7,0),(3,0),(5,0),(1074224023759,0),(3,0),(11,0),(29,0),(3,0),(19,0),(17,0),(3,0),(55699301398751,0),(5,0),(3,0),(7,0),(71,0),(3,0),(5,0),(33090188786449,0),(3,0),(41,0),(7,0),(3,0),(155,0),(37,0),(3,0),(17,0),(5,0),(3,0),(107,0),(8541669509353,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13597 : safe 20936956235 20934028800 1 13597 48 :=
  scan_sound 20936956235 20934028800 1 13597 [(65,0),(3,0),(7,0),(61,0),(3,0),(11,0),(31,0),(3,0),(10157999489291,0),(5,0),(3,0),(43785607094357,0),(53,0),(3,0),(5,0),(8102438947549,0),(3,0),(43,0),(52245902975791,0),(3,0),(13,0),(23,0),(3,0),(7,0),(5,0),(3,0),(65,0),(11,0),(3,0),(5,0),(7,0),(3,0),(19,0),(13,0),(3,0),(79,0),(18972294042307,0),(3,0),(11,0),(5,0),(3,0),(95,0),(14479869095263,0),(3,0),(5,0),(295,0),(3,0),(20537629780253,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13693 : safe 20936956235 20934028800 1 13693 48 :=
  scan_sound 20936956235 20934028800 1 13693 [(44099520028891,0),(3,0),(9050498970479,0),(7,0),(3,0),(71,0),(5,0),(3,0),(45693582996587,0),(12034325779873,0),(3,0),(5,0),(11,0),(3,0),(40777176208583,0),(7950231721021,0),(3,0),(7,0),(53430508438927,0),(3,0),(31,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(59,0),(3,0),(35463064264073,0),(17,0),(3,0),(42810180338459,0),(45101248272337,0),(3,0),(155,0),(5,0),(3,0),(7,0),(47,0),(3,0),(5,0),(23,0),(3,0),(2120390767283,0),(7,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13789 : safe 20936956235 20934028800 1 13789 48 :=
  scan_sound 20936956235 20934028800 1 13789 [(38580359180347,0),(3,0),(13,0),(5,0),(3,0),(115,0),(37,0),(3,0),(5,0),(54634632219649,0),(3,0),(7,0),(19,0),(3,0),(41,0),(13,0),(3,0),(23,0),(5,0),(3,0),(57215108361827,0),(1235,0),(3,0),(5,0),(101,0),(3,0),(40358234962943,0),(109,0),(3,0),(61,0),(11,0),(3,0),(7,0),(5,0),(3,0),(12650726327237,0),(83,0),(3,0),(5,0),(7,0),(3,0),(11,0),(36280925253151,0),(3,0),(41250975308819,0),(9186295725577,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13885 : safe 20936956235 20934028800 1 13885 48 :=
  scan_sound 20936956235 20934028800 1 13885 [(5,0),(3,0),(17,0),(29,0),(3,0),(5,0),(13,0),(3,0),(23844639619883,0),(39570980596321,0),(3,0),(95,0),(7,0),(3,0),(32637895214471,0),(5,0),(3,0),(31,0),(34276661896783,0),(3,0),(5,0),(19,0),(3,0),(14480100768653,0),(31034391479371,0),(3,0),(7,0),(53,0),(3,0),(73,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(17,0),(3,0),(23,0),(57068802226861,0),(3,0),(54212888544929,0),(61,0),(3,0),(89,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_13981 : safe 20936956235 20934028800 1 13981 48 :=
  scan_sound 20936956235 20934028800 1 13981 [(11,0),(3,0),(5,0),(71,0),(3,0),(17,0),(7,0),(3,0),(3980583355019,0),(41023948468417,0),(3,0),(11,0),(5,0),(3,0),(15089218509287,0),(155,0),(3,0),(5,0),(107,0),(3,0),(7,0),(37,0),(3,0),(13,0),(115,0),(3,0),(6396729554111,0),(5,0),(3,0),(101,0),(19,0),(3,0),(5,0),(11,0),(3,0),(37910557289093,0),(13,0),(3,0),(9903834806039,0),(17,0),(3,0),(7,0),(5,0),(3,0),(11,0),(6801987845833,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_14077 : safe 20936956235 20934028800 1 14077 48 :=
  scan_sound 20936956235 20934028800 1 14077 [(7,0),(3,0),(45801441475823,0),(8105450657701,0),(3,0),(16094376608729,0),(73,0),(3,0),(17,0),(5,0),(3,0),(23,0),(59,0),(3,0),(5,0),(9633279259069,0),(3,0),(103,0),(11,0),(3,0),(19,0),(7,0),(3,0),(29,0),(5,0),(3,0),(71,0),(13,0),(3,0),(5,0),(67,0),(3,0),(79,0),(65,0),(3,0),(7,0),(43979462786467,0),(3,0),(32700879827831,0),(5,0),(3,0),(295,0),(7,0),(3,0),(5,0),(31,0),(3,0),(37,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_14173 : safe 20936956235 20934028800 1 14173 48 :=
  scan_sound 20936956235 20934028800 1 14173 [(95,0),(3,0),(33393844453199,0),(11,0),(3,0),(13,0),(5,0),(3,0),(7,0),(23,0),(3,0),(5,0),(155,0),(3,0),(11,0),(7,0),(3,0),(17417561515409,0),(13,0),(3,0),(61,0),(5,0),(3,0),(59,0),(65,0),(3,0),(5,0),(41,0),(3,0),(7,0),(43,0),(3,0),(23,0),(29,0),(3,0),(29616980525381,0),(5,0),(3,0),(95,0),(44181535707853,0),(3,0),(5,0),(53,0),(3,0),(13,0),(17,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_14269 : safe 20936956235 20934028800 1 14269 18 :=
  scan_sound 20936956235 20934028800 1 14269 [(19,0),(3,0),(7,0),(5,0),(3,0),(109,0),(26022654948343,0),(3,0),(5,0),(7,0),(3,0),(31,0),(42558074550451,0),(3,0),(17,0),(79,0),(3,0),(48838669561841,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 20936956235 20934028800 1 := block (n:=7122) (join (join (join (join (join (join (join z_2_1_1_2_11_61 z_2_1_1_2_11_157) (join z_2_1_1_2_11_253 z_2_1_1_2_11_349)) (join (join z_2_1_1_2_11_445 z_2_1_1_2_11_541) (join z_2_1_1_2_11_637 (join z_2_1_1_2_11_733 z_2_1_1_2_11_829)))) (join (join (join z_2_1_1_2_11_925 z_2_1_1_2_11_1021) (join z_2_1_1_2_11_1117 z_2_1_1_2_11_1213)) (join (join z_2_1_1_2_11_1309 z_2_1_1_2_11_1405) (join z_2_1_1_2_11_1501 (join z_2_1_1_2_11_1597 z_2_1_1_2_11_1693))))) (join (join (join (join z_2_1_1_2_11_1789 z_2_1_1_2_11_1885) (join z_2_1_1_2_11_1981 z_2_1_1_2_11_2077)) (join (join z_2_1_1_2_11_2173 z_2_1_1_2_11_2269) (join z_2_1_1_2_11_2365 (join z_2_1_1_2_11_2461 z_2_1_1_2_11_2557)))) (join (join (join z_2_1_1_2_11_2653 z_2_1_1_2_11_2749) (join z_2_1_1_2_11_2845 (join z_2_1_1_2_11_2941 z_2_1_1_2_11_3037))) (join (join z_2_1_1_2_11_3133 z_2_1_1_2_11_3229) (join z_2_1_1_2_11_3325 (join z_2_1_1_2_11_3421 z_2_1_1_2_11_3517)))))) (join (join (join (join (join z_2_1_1_2_11_3613 z_2_1_1_2_11_3709) (join z_2_1_1_2_11_3805 z_2_1_1_2_11_3901)) (join (join z_2_1_1_2_11_3997 z_2_1_1_2_11_4093) (join z_2_1_1_2_11_4189 (join z_2_1_1_2_11_4285 z_2_1_1_2_11_4381)))) (join (join (join z_2_1_1_2_11_4477 z_2_1_1_2_11_4573) (join z_2_1_1_2_11_4669 z_2_1_1_2_11_4765)) (join (join z_2_1_1_2_11_4861 z_2_1_1_2_11_4957) (join z_2_1_1_2_11_5053 (join z_2_1_1_2_11_5149 z_2_1_1_2_11_5245))))) (join (join (join (join z_2_1_1_2_11_5341 z_2_1_1_2_11_5437) (join z_2_1_1_2_11_5533 z_2_1_1_2_11_5629)) (join (join z_2_1_1_2_11_5725 z_2_1_1_2_11_5821) (join z_2_1_1_2_11_5917 (join z_2_1_1_2_11_6013 z_2_1_1_2_11_6109)))) (join (join (join z_2_1_1_2_11_6205 z_2_1_1_2_11_6301) (join z_2_1_1_2_11_6397 (join z_2_1_1_2_11_6493 z_2_1_1_2_11_6589))) (join (join z_2_1_1_2_11_6685 z_2_1_1_2_11_6781) (join z_2_1_1_2_11_6877 (join z_2_1_1_2_11_6973 z_2_1_1_2_11_7069))))))) (join (join (join (join (join (join z_2_1_1_2_11_7165 z_2_1_1_2_11_7261) (join z_2_1_1_2_11_7357 z_2_1_1_2_11_7453)) (join (join z_2_1_1_2_11_7549 z_2_1_1_2_11_7645) (join z_2_1_1_2_11_7741 (join z_2_1_1_2_11_7837 z_2_1_1_2_11_7933)))) (join (join (join z_2_1_1_2_11_8029 z_2_1_1_2_11_8125) (join z_2_1_1_2_11_8221 z_2_1_1_2_11_8317)) (join (join z_2_1_1_2_11_8413 z_2_1_1_2_11_8509) (join z_2_1_1_2_11_8605 (join z_2_1_1_2_11_8701 z_2_1_1_2_11_8797))))) (join (join (join (join z_2_1_1_2_11_8893 z_2_1_1_2_11_8989) (join z_2_1_1_2_11_9085 z_2_1_1_2_11_9181)) (join (join z_2_1_1_2_11_9277 z_2_1_1_2_11_9373) (join z_2_1_1_2_11_9469 (join z_2_1_1_2_11_9565 z_2_1_1_2_11_9661)))) (join (join (join z_2_1_1_2_11_9757 z_2_1_1_2_11_9853) (join z_2_1_1_2_11_9949 (join z_2_1_1_2_11_10045 z_2_1_1_2_11_10141))) (join (join z_2_1_1_2_11_10237 z_2_1_1_2_11_10333) (join z_2_1_1_2_11_10429 (join z_2_1_1_2_11_10525 z_2_1_1_2_11_10621)))))) (join (join (join (join (join z_2_1_1_2_11_10717 z_2_1_1_2_11_10813) (join z_2_1_1_2_11_10909 z_2_1_1_2_11_11005)) (join (join z_2_1_1_2_11_11101 z_2_1_1_2_11_11197) (join z_2_1_1_2_11_11293 (join z_2_1_1_2_11_11389 z_2_1_1_2_11_11485)))) (join (join (join z_2_1_1_2_11_11581 z_2_1_1_2_11_11677) (join z_2_1_1_2_11_11773 (join z_2_1_1_2_11_11869 z_2_1_1_2_11_11965))) (join (join z_2_1_1_2_11_12061 z_2_1_1_2_11_12157) (join z_2_1_1_2_11_12253 (join z_2_1_1_2_11_12349 z_2_1_1_2_11_12445))))) (join (join (join (join z_2_1_1_2_11_12541 z_2_1_1_2_11_12637) (join z_2_1_1_2_11_12733 z_2_1_1_2_11_12829)) (join (join z_2_1_1_2_11_12925 z_2_1_1_2_11_13021) (join z_2_1_1_2_11_13117 (join z_2_1_1_2_11_13213 z_2_1_1_2_11_13309)))) (join (join (join z_2_1_1_2_11_13405 z_2_1_1_2_11_13501) (join z_2_1_1_2_11_13597 (join z_2_1_1_2_11_13693 z_2_1_1_2_11_13789))) (join (join z_2_1_1_2_11_13885 z_2_1_1_2_11_13981) (join z_2_1_1_2_11_14077 (join z_2_1_1_2_11_14173 z_2_1_1_2_11_14269)))))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_61 : safe 20936956235 20934028800 2 61 48 :=
  scan_sound 20936956235 20934028800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_157 : safe 20936956235 20934028800 2 157 48 :=
  scan_sound 20936956235 20934028800 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_253 : safe 20936956235 20934028800 2 253 48 :=
  scan_sound 20936956235 20934028800 2 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_349 : safe 20936956235 20934028800 2 349 48 :=
  scan_sound 20936956235 20934028800 2 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_445 : safe 20936956235 20934028800 2 445 48 :=
  scan_sound 20936956235 20934028800 2 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_541 : safe 20936956235 20934028800 2 541 48 :=
  scan_sound 20936956235 20934028800 2 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_637 : safe 20936956235 20934028800 2 637 48 :=
  scan_sound 20936956235 20934028800 2 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_733 : safe 20936956235 20934028800 2 733 48 :=
  scan_sound 20936956235 20934028800 2 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_829 : safe 20936956235 20934028800 2 829 48 :=
  scan_sound 20936956235 20934028800 2 829 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_925 : safe 20936956235 20934028800 2 925 48 :=
  scan_sound 20936956235 20934028800 2 925 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1021 : safe 20936956235 20934028800 2 1021 48 :=
  scan_sound 20936956235 20934028800 2 1021 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1117 : safe 20936956235 20934028800 2 1117 48 :=
  scan_sound 20936956235 20934028800 2 1117 [(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(17,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1213 : safe 20936956235 20934028800 2 1213 48 :=
  scan_sound 20936956235 20934028800 2 1213 [(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1309 : safe 20936956235 20934028800 2 1309 48 :=
  scan_sound 20936956235 20934028800 2 1309 [(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(0,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1405 : safe 20936956235 20934028800 2 1405 48 :=
  scan_sound 20936956235 20934028800 2 1405 [(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(31,0),(0,0),(3,0),(7,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1501 : safe 20936956235 20934028800 2 1501 48 :=
  scan_sound 20936956235 20934028800 2 1501 [(19,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17,0),(3,0),(37,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(29,0),(3,0),(23,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1597 : safe 20936956235 20934028800 2 1597 48 :=
  scan_sound 20936956235 20934028800 2 1597 [(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(23,0),(3,0),(0,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1693 : safe 20936956235 20934028800 2 1693 48 :=
  scan_sound 20936956235 20934028800 2 1693 [(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(5,0),(3,0),(37,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(0,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1789 : safe 20936956235 20934028800 2 1789 48 :=
  scan_sound 20936956235 20934028800 2 1789 [(0,0),(3,0),(11,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(7,0),(3,0),(23,0),(17,0),(3,0),(0,0),(5,0),(3,0),(31,0),(0,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(0,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1885 : safe 20936956235 20934028800 2 1885 48 :=
  scan_sound 20936956235 20934028800 2 1885 [(5,0),(3,0),(0,0),(31,0),(3,0),(5,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(0,0),(0,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_1981 : safe 20936956235 20934028800 2 1981 48 :=
  scan_sound 20936956235 20934028800 2 1981 [(7,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(43,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(0,0),(3,0),(11,0),(29,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_2077 : safe 20936956235 20934028800 2 2077 48 :=
  scan_sound 20936956235 20934028800 2 2077 [(31,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(11,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_2173 : safe 20936956235 20934028800 2 2173 48 :=
  scan_sound 20936956235 20934028800 2 2173 [(41,0),(3,0),(7,0),(0,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(0,0),(3,0),(0,0),(47,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_2269 : safe 20936956235 20934028800 2 2269 48 :=
  scan_sound 20936956235 20934028800 2 2269 [(0,0),(3,0),(0,0),(5,0),(3,0),(43,0),(0,0),(3,0),(5,0),(0,0),(3,0),(29,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(7,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_2365 : safe 20936956235 20934028800 2 2365 48 :=
  scan_sound 20936956235 20934028800 2 2365 [(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(29,0),(3,0),(0,0),(19,0),(3,0),(0,0),(41,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(31,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_2461 : safe 20936956235 20934028800 2 2461 28 :=
  scan_sound 20936956235 20934028800 2 2461 [(23,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(0,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 20936956235 20934028800 2 := block (n:=1228) (join (join (join (join z_2_1_1_2_12_61 (join z_2_1_1_2_12_157 z_2_1_1_2_12_253)) (join z_2_1_1_2_12_349 (join z_2_1_1_2_12_445 z_2_1_1_2_12_541))) (join (join z_2_1_1_2_12_637 (join z_2_1_1_2_12_733 z_2_1_1_2_12_829)) (join (join z_2_1_1_2_12_925 z_2_1_1_2_12_1021) (join z_2_1_1_2_12_1117 z_2_1_1_2_12_1213)))) (join (join (join z_2_1_1_2_12_1309 (join z_2_1_1_2_12_1405 z_2_1_1_2_12_1501)) (join z_2_1_1_2_12_1597 (join z_2_1_1_2_12_1693 z_2_1_1_2_12_1789))) (join (join z_2_1_1_2_12_1885 (join z_2_1_1_2_12_1981 z_2_1_1_2_12_2077)) (join (join z_2_1_1_2_12_2173 z_2_1_1_2_12_2269) (join z_2_1_1_2_12_2365 z_2_1_1_2_12_2461))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_61 : safe 20936956235 20934028800 3 61 48 :=
  scan_sound 20936956235 20934028800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_157 : safe 20936956235 20934028800 3 157 48 :=
  scan_sound 20936956235 20934028800 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_253 : safe 20936956235 20934028800 3 253 48 :=
  scan_sound 20936956235 20934028800 3 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_349 : safe 20936956235 20934028800 3 349 4 :=
  scan_sound 20936956235 20934028800 3 349 [(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 20936956235 20934028800 3 := block (n:=148) (join (join z_2_1_1_2_13_61 z_2_1_1_2_13_157) (join z_2_1_1_2_13_253 z_2_1_1_2_13_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_61 : safe 20936956235 20934028800 4 61 25 :=
  scan_sound 20936956235 20934028800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 20936956235 20934028800 4 := block (n:=25) z_2_1_1_2_14_61 (by decide)
private lemma b_2_1_1_2_15 : barrier 20936956235 20934028800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 20936956235 20934028800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 20936956235 20934028800 [] := by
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

private lemma row_2_1_1_2 : certified 354863665 348900480 [59] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [59] := branch (takeCase (fun _ => quick 2238116214703 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [59] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6 : certified 327724046764465 322227736456320 [59] := branch (takeCase (fun _ => quick 920939096273263 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 59] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_2_1_2_1 : certified 263285945 259069440 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 59] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 59] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 59] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 59] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 59] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [31, 59] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 59] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

private lemma row_2_2_1_1 : certified 217497085 214189056 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 59] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 59] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 59] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 59] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 59] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_6_1 : certified 1399885840560155 1381205204779392 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 59] := branch (takeCase row_2_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 59] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 59] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 59] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 59] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 59] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 59] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_5_1 : certified 1156427433506215 1141153214423040 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 59] := branch (takeCase row_2_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 59] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 59] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 59] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 59] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_2 : certified 1287591225586315 1271870121625920 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 59] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4_1 : certified 955309618983395 942698498680704 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 59] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 59] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 59] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_3 : certified 1433631818280415 1413502121041920 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 59] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase row_2_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_2 : certified 1063662316788695 1050593119566480 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 59] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 789168815681935 778748569804800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 59] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 59] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 59] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_2 : certified 878677566042835 866311884573984 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 59] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 651922065128555 643263473876352 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 59] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 59] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 59] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 538544314671415 530430640865280 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 59] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 59] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 59] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 59] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 59] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 59] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 59] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 59] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_61 : safe 8780013905 8773632000 1 61 48 :=
  scan_sound 8780013905 8773632000 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_157 : safe 8780013905 8773632000 1 157 48 :=
  scan_sound 8780013905 8773632000 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_253 : safe 8780013905 8773632000 1 253 48 :=
  scan_sound 8780013905 8773632000 1 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_349 : safe 8780013905 8773632000 1 349 48 :=
  scan_sound 8780013905 8773632000 1 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_445 : safe 8780013905 8773632000 1 445 48 :=
  scan_sound 8780013905 8773632000 1 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_541 : safe 8780013905 8773632000 1 541 48 :=
  scan_sound 8780013905 8773632000 1 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_637 : safe 8780013905 8773632000 1 637 48 :=
  scan_sound 8780013905 8773632000 1 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_733 : safe 8780013905 8773632000 1 733 48 :=
  scan_sound 8780013905 8773632000 1 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_829 : safe 8780013905 8773632000 1 829 48 :=
  scan_sound 8780013905 8773632000 1 829 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_925 : safe 8780013905 8773632000 1 925 48 :=
  scan_sound 8780013905 8773632000 1 925 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1021 : safe 8780013905 8773632000 1 1021 48 :=
  scan_sound 8780013905 8773632000 1 1021 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1117 : safe 8780013905 8773632000 1 1117 48 :=
  scan_sound 8780013905 8773632000 1 1117 [(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(17,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1213 : safe 8780013905 8773632000 1 1213 48 :=
  scan_sound 8780013905 8773632000 1 1213 [(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1309 : safe 8780013905 8773632000 1 1309 48 :=
  scan_sound 8780013905 8773632000 1 1309 [(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(1282377765841,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(2176539876979,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1405 : safe 8780013905 8773632000 1 1405 48 :=
  scan_sound 8780013905 8773632000 1 1405 [(5,0),(3,0),(1199181095669,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(1949328964027,0),(3,0),(401082820823,0),(65,0),(3,0),(1413410027837,0),(5,0),(3,0),(2096966898539,0),(11,0),(3,0),(5,0),(1810360397443,0),(3,0),(366223205471,0),(1149223169257,0),(3,0),(31,0),(1287699128119,0),(3,0),(7,0),(5,0),(3,0),(13,0),(115,0),(3,0),(5,0),(7,0),(3,0),(1235,0),(332730039487,0),(3,0),(155,0),(2400394373989,0),(3,0),(1637425892897,0),(5,0),(3,0),(97629584879,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1501 : safe 8780013905 8773632000 1 1501 48 :=
  scan_sound 8780013905 8773632000 1 1501 [(19,0),(3,0),(5,0),(11,0),(3,0),(2651489676611,0),(17,0),(3,0),(37,0),(7,0),(3,0),(1092171969527,0),(5,0),(3,0),(11,0),(1405139814991,0),(3,0),(5,0),(29,0),(3,0),(23,0),(1998397354147,0),(3,0),(7,0),(155,0),(3,0),(677857093157,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(950572873963,0),(3,0),(2745751932551,0),(11,0),(3,0),(19,0),(1488640824799,0),(3,0),(2712939436187,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1597 : safe 8780013905 8773632000 1 1597 48 :=
  scan_sound 8780013905 8773632000 1 1597 [(1756211338393,0),(3,0),(1313350196021,0),(7,0),(3,0),(947946946403,0),(115,0),(3,0),(1562486998217,0),(5,0),(3,0),(2745243399959,0),(1992437661601,0),(3,0),(5,0),(2556384493423,0),(3,0),(7,0),(23,0),(3,0),(65,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(1535373381853,0),(3,0),(11,0),(65,0),(3,0),(425102167463,0),(1945066863409,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1693 : safe 8780013905 8773632000 1 1693 48 :=
  scan_sound 8780013905 8773632000 1 1693 [(2748365319097,0),(3,0),(186931057493,0),(898433820679,0),(3,0),(13,0),(5,0),(3,0),(95,0),(29,0),(3,0),(5,0),(17,0),(3,0),(506941030301,0),(1757819792527,0),(3,0),(11,0),(7,0),(3,0),(787477732337,0),(5,0),(3,0),(37,0),(65,0),(3,0),(5,0),(2185,0),(3,0),(17,0),(3068266197757,0),(3,0),(7,0),(1160515051819,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(2684750610373,0),(3,0),(13,0),(2119407814387,0),(3,0),(1945385192783,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1789 : safe 8780013905 8773632000 1 1789 48 :=
  scan_sound 8780013905 8773632000 1 1789 [(2324812841689,0),(3,0),(11,0),(5,0),(3,0),(7,0),(2690340926221,0),(3,0),(5,0),(13,0),(3,0),(3093885396311,0),(7,0),(3,0),(23,0),(17,0),(3,0),(95,0),(5,0),(3,0),(31,0),(1956121708291,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(2733988625843,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(95,0),(3,0),(5,0),(371371782463,0),(3,0),(65,0),(185614511077,0),(3,0),(1851191911073,0),(2844936756499,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1885 : safe 8780013905 8773632000 1 1885 48 :=
  scan_sound 8780013905 8773632000 1 1885 [(5,0),(3,0),(2936237341589,0),(31,0),(3,0),(5,0),(7,0),(3,0),(2252023303721,0),(11,0),(3,0),(1943976874103,0),(23,0),(3,0),(3170897431517,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(115,0),(747986816137,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(65,0),(1763523832171,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(2701034838977,0),(5,0),(3,0),(296487104399,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_1981 : safe 8780013905 8773632000 1 1981 48 :=
  scan_sound 8780013905 8773632000 1 1981 [(7,0),(3,0),(5,0),(47353294183,0),(3,0),(11,0),(1802398488397,0),(3,0),(1172819288393,0),(3309227424379,0),(3,0),(109153498007,0),(5,0),(3,0),(7,0),(2695529776111,0),(3,0),(5,0),(2081061544213,0),(3,0),(43,0),(7,0),(3,0),(845,0),(595388839849,0),(3,0),(19,0),(5,0),(3,0),(3312948797939,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(65,0),(3,0),(11,0),(29,0),(3,0),(1574886475067,0),(5,0),(3,0),(115,0),(19,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_2077 : safe 8780013905 8773632000 1 2077 48 :=
  scan_sound 8780013905 8773632000 1 2077 [(31,0),(3,0),(1780280361941,0),(2441367319687,0),(3,0),(1150815879683,0),(95,0),(3,0),(7,0),(5,0),(3,0),(2645633732279,0),(11,0),(3,0),(5,0),(7,0),(3,0),(1056537691211,0),(1614660088117,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(2899305387749,0),(65,0),(3,0),(5,0),(2507785227133,0),(3,0),(485013804281,0),(1204157829547,0),(3,0),(19,0),(7,0),(3,0),(3248119565357,0),(5,0),(3,0),(17,0),(115,0),(3,0),(5,0),(11,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_2173 : safe 8780013905 8773632000 1 2173 48 :=
  scan_sound 8780013905 8773632000 1 2173 [(41,0),(3,0),(7,0),(1868933772199,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(95,0),(3,0),(115,0),(47,0),(3,0),(732076502417,0),(5,0),(3,0),(7,0),(2762229671401,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(2876144401433,0),(2689552353739,0),(3,0),(894813036647,0),(5,0),(3,0),(13,0),(3284730471871,0),(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(794137511663,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_2269 : safe 8780013905 8773632000 1 2269 48 :=
  scan_sound 8780013905 8773632000 1 2269 [(648538418809,0),(3,0),(2496871033877,0),(5,0),(3,0),(43,0),(551194458541,0),(3,0),(5,0),(65,0),(3,0),(29,0),(155,0),(3,0),(2528200524893,0),(11,0),(3,0),(7,0),(5,0),(3,0),(1622389678769,0),(317983957411,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(3163043982137,0),(5,0),(3,0),(65,0),(3144857579281,0),(3,0),(5,0),(1756785016543,0),(3,0),(3072517314971,0),(13,0),(3,0),(198110220353,0),(7,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_2365 : safe 8780013905 8773632000 1 2365 48 :=
  scan_sound 8780013905 8773632000 1 2365 [(5,0),(3,0),(23,0),(3506244901351,0),(3,0),(5,0),(3281470848973,0),(3,0),(3772226551241,0),(3312603470587,0),(3,0),(7,0),(1348466813089,0),(3,0),(95,0),(5,0),(3,0),(704159095979,0),(7,0),(3,0),(5,0),(29,0),(3,0),(1961297553311,0),(19,0),(3,0),(2015,0),(41,0),(3,0),(3821034752627,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(115,0),(3,0),(844909360781,0),(7,0),(3,0),(204054144443,0),(31,0),(3,0),(11,0),(5,0),(3,0),(2209243683119,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_2461 : safe 8780013905 8773632000 1 2461 48 :=
  scan_sound 8780013905 8773632000 1 2461 [(23,0),(3,0),(5,0),(2180217651463,0),(3,0),(7,0),(2421595844077,0),(3,0),(295,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(2131193703907,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(749989518791,0),(17,0),(3,0),(43,0),(3319854897439,0),(3,0),(3931612137947,0),(5,0),(3,0),(3857473395329,0),(2224702429171,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_2557 : safe 8780013905 8773632000 1 2557 48 :=
  scan_sound 8780013905 8773632000 1 2557 [(4144848673753,0),(3,0),(13,0),(11,0),(3,0),(17,0),(7,0),(3,0),(31,0),(5,0),(3,0),(1628773555799,0),(29,0),(3,0),(5,0),(13,0),(3,0),(1480594564331,0),(1401391946197,0),(3,0),(7,0),(23,0),(3,0),(19,0),(5,0),(3,0),(4423989742469,0),(7,0),(3,0),(5,0),(3444164816413,0),(3,0),(2185,0),(43,0),(3,0),(37,0),(11,0),(3,0),(4075111455437,0),(5,0),(3,0),(7,0),(19,0),(3,0),(5,0),(2302904692243,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_2653 : safe 8780013905 8773632000 1 2653 48 :=
  scan_sound 8780013905 8773632000 1 2653 [(7,0),(3,0),(180492770453,0),(95,0),(3,0),(4156808771267,0),(5,0),(3,0),(17,0),(1334320930651,0),(3,0),(5,0),(65,0),(3,0),(7,0),(1130942068687,0),(3,0),(1662729276683,0),(1596580108789,0),(3,0),(738780514097,0),(5,0),(3,0),(361803559679,0),(37,0),(3,0),(5,0),(1573259986903,0),(3,0),(207857382611,0),(6785,0),(3,0),(11,0),(4354755594859,0),(3,0),(7,0),(5,0),(3,0),(65,0),(3043376304991,0),(3,0),(5,0),(7,0),(3,0),(364145394881,0),(13,0),(3,0),(41,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_2749 : safe 8780013905 8773632000 1 2749 2 :=
  scan_sound 8780013905 8773632000 1 2749 [(3763279471129,0),(3,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 8780013905 8773632000 1 := block (n:=1346) (join (join (join (join z_3_1_1_1_11_61 (join z_3_1_1_1_11_157 z_3_1_1_1_11_253)) (join (join z_3_1_1_1_11_349 z_3_1_1_1_11_445) (join z_3_1_1_1_11_541 z_3_1_1_1_11_637))) (join (join z_3_1_1_1_11_733 (join z_3_1_1_1_11_829 z_3_1_1_1_11_925)) (join (join z_3_1_1_1_11_1021 z_3_1_1_1_11_1117) (join z_3_1_1_1_11_1213 z_3_1_1_1_11_1309)))) (join (join (join z_3_1_1_1_11_1405 (join z_3_1_1_1_11_1501 z_3_1_1_1_11_1597)) (join (join z_3_1_1_1_11_1693 z_3_1_1_1_11_1789) (join z_3_1_1_1_11_1885 z_3_1_1_1_11_1981))) (join (join (join z_3_1_1_1_11_2077 z_3_1_1_1_11_2173) (join z_3_1_1_1_11_2269 z_3_1_1_1_11_2365)) (join (join z_3_1_1_1_11_2461 z_3_1_1_1_11_2557) (join z_3_1_1_1_11_2653 z_3_1_1_1_11_2749))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_61 : safe 8780013905 8773632000 2 61 48 :=
  scan_sound 8780013905 8773632000 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_157 : safe 8780013905 8773632000 2 157 48 :=
  scan_sound 8780013905 8773632000 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_253 : safe 8780013905 8773632000 2 253 48 :=
  scan_sound 8780013905 8773632000 2 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_349 : safe 8780013905 8773632000 2 349 48 :=
  scan_sound 8780013905 8773632000 2 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_445 : safe 8780013905 8773632000 2 445 48 :=
  scan_sound 8780013905 8773632000 2 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_541 : safe 8780013905 8773632000 2 541 48 :=
  scan_sound 8780013905 8773632000 2 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_637 : safe 8780013905 8773632000 2 637 48 :=
  scan_sound 8780013905 8773632000 2 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_733 : safe 8780013905 8773632000 2 733 48 :=
  scan_sound 8780013905 8773632000 2 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_829 : safe 8780013905 8773632000 2 829 48 :=
  scan_sound 8780013905 8773632000 2 829 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_925 : safe 8780013905 8773632000 2 925 48 :=
  scan_sound 8780013905 8773632000 2 925 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1021 : safe 8780013905 8773632000 2 1021 48 :=
  scan_sound 8780013905 8773632000 2 1021 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1117 : safe 8780013905 8773632000 2 1117 48 :=
  scan_sound 8780013905 8773632000 2 1117 [(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(17,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1213 : safe 8780013905 8773632000 2 1213 48 :=
  scan_sound 8780013905 8773632000 2 1213 [(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1309 : safe 8780013905 8773632000 2 1309 48 :=
  scan_sound 8780013905 8773632000 2 1309 [(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(889959976181221,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1405 : safe 8780013905 8773632000 2 1405 48 :=
  scan_sound 8780013905 8773632000 2 1405 [(5,0),(3,0),(646420921671541,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(1568515363318549,0),(3,0),(1050502157883949,0),(1096574542189981,0),(3,0),(65,0),(5,0),(3,0),(65,0),(11,0),(3,0),(5,0),(1105352996348869,0),(3,0),(2945,0),(1542463390897069,0),(3,0),(31,0),(65,0),(3,0),(7,0),(5,0),(3,0),(13,0),(2533991072520181,0),(3,0),(5,0),(7,0),(3,0),(3270671605141861,0),(1312061717341789,0),(3,0),(1239685231381909,0),(95,0),(3,0),(2945,0),(5,0),(3,0),(2341965652215421,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1501 : safe 8780013905 8773632000 2 1501 48 :=
  scan_sound 8780013905 8773632000 2 1501 [(19,0),(3,0),(5,0),(11,0),(3,0),(65,0),(17,0),(3,0),(37,0),(7,0),(3,0),(2293611310515949,0),(5,0),(3,0),(11,0),(95,0),(3,0),(5,0),(29,0),(3,0),(23,0),(845,0),(3,0),(7,0),(1624173196701421,0),(3,0),(2949842168429269,0),(5,0),(3,0),(417116297762341,0),(7,0),(3,0),(5,0),(3240939785534389,0),(3,0),(2783991223407181,0),(11,0),(3,0),(19,0),(1747569431505181,0),(3,0),(3453086173979989,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1597 : safe 8780013905 8773632000 2 1597 48 :=
  scan_sound 8780013905 8773632000 2 1597 [(360518269366669,0),(3,0),(1534482416197621,0),(7,0),(3,0),(95,0),(4418527509386341,0),(3,0),(1957209109900909,0),(5,0),(3,0),(1857731619154861,0),(65,0),(3,0),(5,0),(3892151699373949,0),(3,0),(7,0),(23,0),(3,0),(155,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(4186188676125829,0),(3,0),(11,0),(4185497920821109,0),(3,0),(845,0),(183162972336061,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1693 : safe 8780013905 8773632000 2 1693 48 :=
  scan_sound 8780013905 8773632000 2 1693 [(65,0),(3,0),(3798647627887669,0),(2015,0),(3,0),(13,0),(5,0),(3,0),(269300484493741,0),(29,0),(3,0),(5,0),(17,0),(3,0),(95,0),(4832260392703549,0),(3,0),(11,0),(7,0),(3,0),(751179923190589,0),(5,0),(3,0),(37,0),(155,0),(3,0),(5,0),(3492002784029869,0),(3,0),(17,0),(4263098443177669,0),(3,0),(7,0),(95,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(2869060218639589,0),(3,0),(631357299397309,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1789 : safe 8780013905 8773632000 2 1789 48 :=
  scan_sound 8780013905 8773632000 2 1789 [(3431641527257101,0),(3,0),(11,0),(5,0),(3,0),(7,0),(4805887222229221,0),(3,0),(5,0),(13,0),(3,0),(3774756618624301,0),(7,0),(3,0),(23,0),(17,0),(3,0),(2015,0),(5,0),(3,0),(31,0),(95,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(2994417322804069,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(531184143997501,0),(3,0),(5,0),(5066485151908189,0),(3,0),(1237837460421781,0),(95,0),(3,0),(1498541511595549,0),(835861191241381,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1885 : safe 8780013905 8773632000 2 1885 48 :=
  scan_sound 8780013905 8773632000 2 1885 [(5,0),(3,0),(3487226981483701,0),(31,0),(3,0),(5,0),(7,0),(3,0),(65,0),(11,0),(3,0),(1235,0),(23,0),(3,0),(5904842561419909,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(5762544942429661,0),(65,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(95,0),(5799239719549621,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(3851423752205149,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_1981 : safe 8780013905 8773632000 2 1981 48 :=
  scan_sound 8780013905 8773632000 2 1981 [(7,0),(3,0),(5,0),(95,0),(3,0),(11,0),(315002300112229,0),(3,0),(6078662517001069,0),(6922605526000021,0),(3,0),(5177074473053869,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(4016790945623989,0),(3,0),(43,0),(7,0),(3,0),(3705766584379549,0),(6308613362695981,0),(3,0),(19,0),(5,0),(3,0),(4966769585475301,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(6132401915438269,0),(3,0),(11,0),(29,0),(3,0),(1235,0),(5,0),(3,0),(5033250736687261,0),(19,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_2077 : safe 8780013905 8773632000 2 2077 48 :=
  scan_sound 8780013905 8773632000 2 2077 [(31,0),(3,0),(1766748365796661,0),(65,0),(3,0),(2110122369754309,0),(65,0),(3,0),(7,0),(5,0),(3,0),(7620186204679021,0),(11,0),(3,0),(5,0),(7,0),(3,0),(4005578471776501,0),(155,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(1017254780752981,0),(2927656240902061,0),(3,0),(5,0),(1293806912698309,0),(3,0),(65,0),(209113383512629,0),(3,0),(19,0),(7,0),(3,0),(2768486308760869,0),(5,0),(3,0),(17,0),(65,0),(3,0),(5,0),(11,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_2173 : safe 8780013905 8773632000 2 2173 48 :=
  scan_sound 8780013905 8773632000 2 2173 [(41,0),(3,0),(7,0),(1179350270285581,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(4601497930780669,0),(3,0),(6950359076840629,0),(47,0),(3,0),(65,0),(5,0),(3,0),(7,0),(4378174333668781,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(155,0),(65,0),(3,0),(1401877029023629,0),(5,0),(3,0),(13,0),(1185829678947421,0),(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(540810939505789,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_2269 : safe 8780013905 8773632000 2 2269 48 :=
  scan_sound 8780013905 8773632000 2 2269 [(3639976930448461,0),(3,0),(1722235709146549,0),(5,0),(3,0),(43,0),(4884425213620261,0),(3,0),(5,0),(95,0),(3,0),(29,0),(8415383552888029,0),(3,0),(65,0),(11,0),(3,0),(7,0),(5,0),(3,0),(7261182822871741,0),(530516030900101,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(5358083087395789,0),(5,0),(3,0),(2391717488359501,0),(5686101946505341,0),(3,0),(5,0),(4435215210602269,0),(3,0),(1211459512763221,0),(13,0),(3,0),(6813236107073629,0),(7,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_2365 : safe 8780013905 8773632000 2 2365 48 :=
  scan_sound 8780013905 8773632000 2 2365 [(5,0),(3,0),(23,0),(6785078893527181,0),(3,0),(5,0),(8148070832219749,0),(3,0),(155,0),(476365201264789,0),(3,0),(7,0),(5269542825308701,0),(3,0),(9764052896767429,0),(5,0),(3,0),(4488743102010421,0),(7,0),(3,0),(5,0),(29,0),(3,0),(6893403795481501,0),(19,0),(3,0),(7388462894503189,0),(41,0),(3,0),(155,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6935699358603709,0),(3,0),(8726652469639141,0),(7,0),(3,0),(65,0),(31,0),(3,0),(11,0),(5,0),(3,0),(1910727740998141,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_2461 : safe 8780013905 8773632000 2 2461 48 :=
  scan_sound 8780013905 8773632000 2 2461 [(23,0),(3,0),(5,0),(5426367181613389,0),(3,0),(7,0),(65,0),(3,0),(95,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(4170861185080069,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1635996133904581,0),(3,0),(5,0),(7,0),(3,0),(65,0),(17,0),(3,0),(43,0),(9275395703737501,0),(3,0),(706592790371029,0),(5,0),(3,0),(9906581625305821,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_2557 : safe 8780013905 8773632000 2 2557 48 :=
  scan_sound 8780013905 8773632000 2 2557 [(16055,0),(3,0),(13,0),(11,0),(3,0),(17,0),(7,0),(3,0),(31,0),(5,0),(3,0),(1502221734535981,0),(29,0),(3,0),(5,0),(13,0),(3,0),(95,0),(7917552002130229,0),(3,0),(7,0),(23,0),(3,0),(19,0),(5,0),(3,0),(2015,0),(7,0),(3,0),(5,0),(1247626950742789,0),(3,0),(1734908257757581,0),(43,0),(3,0),(37,0),(11,0),(3,0),(95,0),(5,0),(3,0),(7,0),(19,0),(3,0),(5,0),(3024102026927269,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_2653 : safe 8780013905 8773632000 2 2653 48 :=
  scan_sound 8780013905 8773632000 2 2653 [(7,0),(3,0),(6852894238607029,0),(3513490371764941,0),(3,0),(8240799907229509,0),(5,0),(3,0),(17,0),(2945,0),(3,0),(5,0),(307113389289949,0),(3,0),(7,0),(6004887414227389,0),(3,0),(65,0),(11564439485795701,0),(3,0),(11970632036919229,0),(5,0),(3,0),(7969579583302621,0),(37,0),(3,0),(5,0),(65,0),(3,0),(7506812644203301,0),(65,0),(3,0),(11,0),(12743502922414261,0),(3,0),(7,0),(5,0),(3,0),(5944079223855781,0),(11658810332191261,0),(3,0),(5,0),(7,0),(3,0),(10310762099899741,0),(13,0),(3,0),(41,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_2749 : safe 8780013905 8773632000 2 2749 2 :=
  scan_sound 8780013905 8773632000 2 2749 [(8550664893307021,0),(3,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 8780013905 8773632000 2 := block (n:=1346) (join (join (join (join z_3_1_1_1_12_61 (join z_3_1_1_1_12_157 z_3_1_1_1_12_253)) (join (join z_3_1_1_1_12_349 z_3_1_1_1_12_445) (join z_3_1_1_1_12_541 z_3_1_1_1_12_637))) (join (join z_3_1_1_1_12_733 (join z_3_1_1_1_12_829 z_3_1_1_1_12_925)) (join (join z_3_1_1_1_12_1021 z_3_1_1_1_12_1117) (join z_3_1_1_1_12_1213 z_3_1_1_1_12_1309)))) (join (join (join z_3_1_1_1_12_1405 (join z_3_1_1_1_12_1501 z_3_1_1_1_12_1597)) (join (join z_3_1_1_1_12_1693 z_3_1_1_1_12_1789) (join z_3_1_1_1_12_1885 z_3_1_1_1_12_1981))) (join (join (join z_3_1_1_1_12_2077 z_3_1_1_1_12_2173) (join z_3_1_1_1_12_2269 z_3_1_1_1_12_2365)) (join (join z_3_1_1_1_12_2461 z_3_1_1_1_12_2557) (join z_3_1_1_1_12_2653 z_3_1_1_1_12_2749))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_61 : safe 8780013905 8773632000 3 61 48 :=
  scan_sound 8780013905 8773632000 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_157 : safe 8780013905 8773632000 3 157 48 :=
  scan_sound 8780013905 8773632000 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_253 : safe 8780013905 8773632000 3 253 48 :=
  scan_sound 8780013905 8773632000 3 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_349 : safe 8780013905 8773632000 3 349 47 :=
  scan_sound 8780013905 8773632000 3 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 8780013905 8773632000 3 := block (n:=191) (join (join z_3_1_1_1_13_61 z_3_1_1_1_13_157) (join z_3_1_1_1_13_253 z_3_1_1_1_13_349)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_61 : safe 8780013905 8773632000 4 61 35 :=
  scan_sound 8780013905 8773632000 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 8780013905 8773632000 4 := block (n:=35) z_3_1_1_1_14_61 (by decide)
private lemma b_3_1_1_1_15 : barrier 8780013905 8773632000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 8780013905 8773632000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 8780013905 8773632000 [] := by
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

private lemma row_3_1_1_1 : certified 148813795 146227200 [59] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 82358499599 (by decide)) (takeCase (fun _ => quick 5230144999741 (by decide)) (takeCase (fun _ => quick 170177996100839 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 59] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 59] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 59] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 59] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_2 : certified 1290970237404445 1272215038348800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 59] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6_1 : certified 957816627751685 942950930790400 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 59] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 59] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 59] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 59] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 59] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_3 : certified 1437394082856745 1420280373657600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 59] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase row_3_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_2 : certified 1066453674377585 1053725777339760 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 59] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 791239822925305 781009352847360 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 59] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 59] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 59] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 59] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_3 : certified 1187412503229485 1173344916889600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 59] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase row_3_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_2 : certified 880983470138005 870586391808000 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 59] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 653632897199165 645270669209600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 59] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 59] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 59] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_3 : certified 980905980928705 967539189227520 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 59] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 727768953592265 719128751192880 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 59] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 539957610729745 533051736268800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 59] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 59] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 59] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 601200439924045 592988853542400 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 59] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 446051939298485 440312636467200 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 59] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 59] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 59] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 368477688985705 363078781685760 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 59] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 59] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 59] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 59] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 59] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 59] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 59] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [31, 59] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 59] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 59] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_61 : safe 114140180765 114060902400 1 61 48 :=
  scan_sound 114140180765 114060902400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_157 : safe 114140180765 114060902400 1 157 48 :=
  scan_sound 114140180765 114060902400 1 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_253 : safe 114140180765 114060902400 1 253 48 :=
  scan_sound 114140180765 114060902400 1 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_349 : safe 114140180765 114060902400 1 349 48 :=
  scan_sound 114140180765 114060902400 1 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_445 : safe 114140180765 114060902400 1 445 48 :=
  scan_sound 114140180765 114060902400 1 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_541 : safe 114140180765 114060902400 1 541 48 :=
  scan_sound 114140180765 114060902400 1 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_637 : safe 114140180765 114060902400 1 637 48 :=
  scan_sound 114140180765 114060902400 1 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_733 : safe 114140180765 114060902400 1 733 48 :=
  scan_sound 114140180765 114060902400 1 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_829 : safe 114140180765 114060902400 1 829 48 :=
  scan_sound 114140180765 114060902400 1 829 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_925 : safe 114140180765 114060902400 1 925 48 :=
  scan_sound 114140180765 114060902400 1 925 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1021 : safe 114140180765 114060902400 1 1021 48 :=
  scan_sound 114140180765 114060902400 1 1021 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1117 : safe 114140180765 114060902400 1 1117 48 :=
  scan_sound 114140180765 114060902400 1 1117 [(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(17,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1213 : safe 114140180765 114060902400 1 1213 48 :=
  scan_sound 114140180765 114060902400 1 1213 [(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1309 : safe 114140180765 114060902400 1 1309 48 :=
  scan_sound 114140180765 114060902400 1 1309 [(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(0,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1405 : safe 114140180765 114060902400 1 1405 48 :=
  scan_sound 114140180765 114060902400 1 1405 [(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(27791528758103,0),(11,0),(3,0),(5,0),(20863149405391,0),(3,0),(13536866758427,0),(22773761822029,0),(3,0),(31,0),(20544079988563,0),(3,0),(7,0),(5,0),(3,0),(13,0),(115,0),(3,0),(5,0),(7,0),(3,0),(1235,0),(10490633597179,0),(3,0),(155,0),(17797314964153,0),(3,0),(21833059085669,0),(5,0),(3,0),(5661483432683,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1501 : safe 114140180765 114060902400 1 1501 48 :=
  scan_sound 114140180765 114060902400 1 1501 [(19,0),(3,0),(5,0),(11,0),(3,0),(8608706379407,0),(17,0),(3,0),(37,0),(7,0),(3,0),(25965008961299,0),(5,0),(3,0),(11,0),(17766545752267,0),(3,0),(5,0),(29,0),(3,0),(23,0),(24484861220719,0),(3,0),(7,0),(155,0),(3,0),(26446132338809,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(35098831955671,0),(3,0),(21787054821347,0),(11,0),(3,0),(19,0),(19012543252123,0),(3,0),(7296827697479,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1597 : safe 114140180765 114060902400 1 1597 48 :=
  scan_sound 114140180765 114060902400 1 1597 [(14438481256381,0),(3,0),(9563090621897,0),(7,0),(3,0),(24129111339311,0),(115,0),(3,0),(24625882623149,0),(5,0),(3,0),(25543709566643,0),(15227826521317,0),(3,0),(5,0),(18571820409451,0),(3,0),(7,0),(23,0),(3,0),(65,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(21286489739281,0),(3,0),(11,0),(65,0),(3,0),(22804119724931,0),(13210138163893,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1693 : safe 114140180765 114060902400 1 1693 48 :=
  scan_sound 114140180765 114060902400 1 1693 [(22753849213789,0),(3,0),(20667767768681,0),(34479005757283,0),(3,0),(13,0),(5,0),(3,0),(95,0),(29,0),(3,0),(5,0),(17,0),(3,0),(5475015576017,0),(5316296711179,0),(3,0),(11,0),(7,0),(3,0),(5116917673589,0),(5,0),(3,0),(37,0),(65,0),(3,0),(5,0),(2185,0),(3,0),(17,0),(17813345424049,0),(3,0),(7,0),(29875772579863,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(39750641195161,0),(3,0),(13,0),(10402801591039,0),(3,0),(22730671427531,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1789 : safe 114140180765 114060902400 1 1789 48 :=
  scan_sound 114140180765 114060902400 1 1789 [(2655967219453,0),(3,0),(11,0),(5,0),(3,0),(7,0),(15469659799297,0),(3,0),(5,0),(13,0),(3,0),(2194440568307,0),(7,0),(3,0),(23,0),(17,0),(3,0),(95,0),(5,0),(3,0),(31,0),(12144140406607,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(16850963236031,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(95,0),(3,0),(5,0),(6525957085051,0),(3,0),(65,0),(26029817957689,0),(3,0),(16298263344101,0),(12235037534623,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1885 : safe 114140180765 114060902400 1 1885 48 :=
  scan_sound 114140180765 114060902400 1 1885 [(5,0),(3,0),(40442276003753,0),(31,0),(3,0),(5,0),(7,0),(3,0),(38546596488077,0),(11,0),(3,0),(12857396620691,0),(23,0),(3,0),(2342952367889,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(115,0),(19604206805869,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(65,0),(8070799325527,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(30188260977029,0),(5,0),(3,0),(596401466123,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_1981 : safe 114140180765 114060902400 1 1981 48 :=
  scan_sound 114140180765 114060902400 1 1981 [(7,0),(3,0),(5,0),(20970661876291,0),(3,0),(11,0),(34764766782529,0),(3,0),(22412447111981,0),(45499047574183,0),(3,0),(20619875956019,0),(5,0),(3,0),(7,0),(41400772073707,0),(3,0),(5,0),(28095139470121,0),(3,0),(43,0),(7,0),(3,0),(845,0),(22459248956173,0),(3,0),(19,0),(5,0),(3,0),(1391095048703,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(65,0),(3,0),(11,0),(29,0),(3,0),(21540304224359,0),(5,0),(3,0),(115,0),(19,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_2077 : safe 114140180765 114060902400 1 2077 48 :=
  scan_sound 114140180765 114060902400 1 2077 [(31,0),(3,0),(40015622559977,0),(6431862640099,0),(3,0),(1548506117711,0),(95,0),(3,0),(7,0),(5,0),(3,0),(6984058934483,0),(11,0),(3,0),(5,0),(7,0),(3,0),(21938541619127,0),(41397154448329,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(38834484847673,0),(65,0),(3,0),(5,0),(21762574232881,0),(3,0),(34220134908317,0),(17603327881879,0),(3,0),(19,0),(7,0),(3,0),(31193150543009,0),(5,0),(3,0),(17,0),(115,0),(3,0),(5,0),(11,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_2173 : safe 114140180765 114060902400 1 2173 48 :=
  scan_sound 114140180765 114060902400 1 2173 [(41,0),(3,0),(7,0),(36632016757123,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(95,0),(3,0),(115,0),(47,0),(3,0),(2224058334869,0),(5,0),(3,0),(7,0),(11546301033037,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(27717512715581,0),(19185247150903,0),(3,0),(18678029193539,0),(5,0),(3,0),(13,0),(14074101530107,0),(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(12341107484651,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_2269 : safe 114140180765 114060902400 1 2269 48 :=
  scan_sound 114140180765 114060902400 1 2269 [(9562003038493,0),(3,0),(15065864114729,0),(5,0),(3,0),(43,0),(10377701546017,0),(3,0),(5,0),(65,0),(3,0),(29,0),(155,0),(3,0),(44302435922321,0),(11,0),(3,0),(7,0),(5,0),(3,0),(4491983708213,0),(33437335653487,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(4898106237149,0),(5,0),(3,0),(65,0),(22629633926677,0),(3,0),(5,0),(45280700470171,0),(3,0),(23599641816647,0),(13,0),(3,0),(3825777463301,0),(7,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_2365 : safe 114140180765 114060902400 1 2365 48 :=
  scan_sound 114140180765 114060902400 1 2365 [(5,0),(3,0),(23,0),(9402495373507,0),(3,0),(5,0),(23900821114561,0),(3,0),(199254100397,0),(779414191399,0),(3,0),(7,0),(46243211399653,0),(3,0),(95,0),(5,0),(3,0),(30723879807383,0),(7,0),(3,0),(5,0),(29,0),(3,0),(18395331325787,0),(19,0),(3,0),(2015,0),(41,0),(3,0),(50768737948799,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(115,0),(3,0),(12644928647297,0),(7,0),(3,0),(47079818724071,0),(31,0),(3,0),(11,0),(5,0),(3,0),(35466947326763,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_2461 : safe 114140180765 114060902400 1 2461 48 :=
  scan_sound 114140180765 114060902400 1 2461 [(23,0),(3,0),(5,0),(55015424207971,0),(3,0),(7,0),(8543424122209,0),(3,0),(295,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(36903299545519,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(52206409239587,0),(17,0),(3,0),(43,0),(46410873194203,0),(3,0),(22301817016199,0),(5,0),(3,0),(8018440811333,0),(29809850021887,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_2557 : safe 114140180765 114060902400 1 2557 48 :=
  scan_sound 114140180765 114060902400 1 2557 [(30285323766781,0),(3,0),(13,0),(11,0),(3,0),(17,0),(7,0),(3,0),(31,0),(5,0),(3,0),(54657055316723,0),(29,0),(3,0),(5,0),(13,0),(3,0),(7665693491927,0),(37108431996649,0),(3,0),(7,0),(23,0),(3,0),(19,0),(5,0),(3,0),(31344049300313,0),(7,0),(3,0),(5,0),(29267661099601,0),(3,0),(2185,0),(43,0),(3,0),(37,0),(11,0),(3,0),(8897538463169,0),(5,0),(3,0),(7,0),(19,0),(3,0),(5,0),(47646543642271,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_2653 : safe 114140180765 114060902400 1 2653 48 :=
  scan_sound 114140180765 114060902400 1 2653 [(7,0),(3,0),(34810897687721,0),(95,0),(3,0),(46097659825679,0),(5,0),(3,0),(17,0),(14230658046727,0),(3,0),(5,0),(65,0),(3,0),(7,0),(24393022587979,0),(3,0),(58105866462071,0),(13092265500553,0),(3,0),(27585398077109,0),(5,0),(3,0),(20726365876283,0),(37,0),(3,0),(5,0),(59559821953651,0),(3,0),(5921599107167,0),(6785,0),(3,0),(11,0),(26687809363543,0),(3,0),(7,0),(5,0),(3,0),(65,0),(24884329699867,0),(3,0),(5,0),(7,0),(3,0),(52053825140357,0),(13,0),(3,0),(41,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_2749 : safe 114140180765 114060902400 1 2749 48 :=
  scan_sound 114140180765 114060902400 1 2749 [(59372819503933,0),(3,0),(5199693573449,0),(5,0),(3,0),(31,0),(11,0),(3,0),(5,0),(48040646246311,0),(3,0),(17,0),(47,0),(3,0),(30182962425521,0),(7,0),(3,0),(11,0),(5,0),(3,0),(155,0),(62424415879567,0),(3,0),(5,0),(28348607459341,0),(3,0),(29824950662297,0),(42195803036179,0),(3,0),(7,0),(53,0),(3,0),(29,0),(5,0),(3,0),(6443724496643,0),(7,0),(3,0),(5,0),(11,0),(3,0),(19,0),(65,0),(3,0),(52904131892261,0),(17,0),(3,0),(53750592121259,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_11_2845 : safe 114140180765 114060902400 1 2845 17 :=
  scan_sound 114140180765 114060902400 1 2845 [(5,0),(3,0),(7,0),(3565,0),(3,0),(5,0),(15391690053601,0),(3,0),(19835649087437,0),(7,0),(3,0),(47,0),(19,0),(3,0),(13,0),(5,0),(3,0)] (by decide)
private lemma b_4_1_1_1_11 : barrier 114140180765 114060902400 1 := block (n:=1409) (join (join (join (join z_4_1_1_1_11_61 (join z_4_1_1_1_11_157 z_4_1_1_1_11_253)) (join (join z_4_1_1_1_11_349 z_4_1_1_1_11_445) (join z_4_1_1_1_11_541 z_4_1_1_1_11_637))) (join (join (join z_4_1_1_1_11_733 z_4_1_1_1_11_829) (join z_4_1_1_1_11_925 z_4_1_1_1_11_1021)) (join (join z_4_1_1_1_11_1117 z_4_1_1_1_11_1213) (join z_4_1_1_1_11_1309 z_4_1_1_1_11_1405)))) (join (join (join z_4_1_1_1_11_1501 (join z_4_1_1_1_11_1597 z_4_1_1_1_11_1693)) (join (join z_4_1_1_1_11_1789 z_4_1_1_1_11_1885) (join z_4_1_1_1_11_1981 z_4_1_1_1_11_2077))) (join (join (join z_4_1_1_1_11_2173 z_4_1_1_1_11_2269) (join z_4_1_1_1_11_2365 z_4_1_1_1_11_2461)) (join (join z_4_1_1_1_11_2557 z_4_1_1_1_11_2653) (join z_4_1_1_1_11_2749 z_4_1_1_1_11_2845))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_61 : safe 114140180765 114060902400 2 61 48 :=
  scan_sound 114140180765 114060902400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_157 : safe 114140180765 114060902400 2 157 48 :=
  scan_sound 114140180765 114060902400 2 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_253 : safe 114140180765 114060902400 2 253 48 :=
  scan_sound 114140180765 114060902400 2 253 [(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_349 : safe 114140180765 114060902400 2 349 48 :=
  scan_sound 114140180765 114060902400 2 349 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_445 : safe 114140180765 114060902400 2 445 48 :=
  scan_sound 114140180765 114060902400 2 445 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_541 : safe 114140180765 114060902400 2 541 48 :=
  scan_sound 114140180765 114060902400 2 541 [(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_637 : safe 114140180765 114060902400 2 637 48 :=
  scan_sound 114140180765 114060902400 2 637 [(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_733 : safe 114140180765 114060902400 2 733 48 :=
  scan_sound 114140180765 114060902400 2 733 [(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_829 : safe 114140180765 114060902400 2 829 48 :=
  scan_sound 114140180765 114060902400 2 829 [(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_925 : safe 114140180765 114060902400 2 925 48 :=
  scan_sound 114140180765 114060902400 2 925 [(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_1021 : safe 114140180765 114060902400 2 1021 48 :=
  scan_sound 114140180765 114060902400 2 1021 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_1117 : safe 114140180765 114060902400 2 1117 48 :=
  scan_sound 114140180765 114060902400 2 1117 [(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(17,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_1213 : safe 114140180765 114060902400 2 1213 48 :=
  scan_sound 114140180765 114060902400 2 1213 [(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_1309 : safe 114140180765 114060902400 2 1309 48 :=
  scan_sound 114140180765 114060902400 2 1309 [(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(0,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_12_1405 : safe 114140180765 114060902400 2 1405 13 :=
  scan_sound 114140180765 114060902400 2 1405 [(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_4_1_1_1_12 : barrier 114140180765 114060902400 2 := block (n:=685) (join (join (join z_4_1_1_1_12_61 (join z_4_1_1_1_12_157 z_4_1_1_1_12_253)) (join (join z_4_1_1_1_12_349 z_4_1_1_1_12_445) (join z_4_1_1_1_12_541 z_4_1_1_1_12_637))) (join (join (join z_4_1_1_1_12_733 z_4_1_1_1_12_829) (join z_4_1_1_1_12_925 z_4_1_1_1_12_1021)) (join (join z_4_1_1_1_12_1117 z_4_1_1_1_12_1213) (join z_4_1_1_1_12_1309 z_4_1_1_1_12_1405)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_13_61 : safe 114140180765 114060902400 3 61 48 :=
  scan_sound 114140180765 114060902400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_13_157 : safe 114140180765 114060902400 3 157 38 :=
  scan_sound 114140180765 114060902400 3 157 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_4_1_1_1_13 : barrier 114140180765 114060902400 3 := block (n:=86) (join z_4_1_1_1_13_61 z_4_1_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_4_1_1_1_14_61 : safe 114140180765 114060902400 4 61 9 :=
  scan_sound 114140180765 114060902400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma b_4_1_1_1_14 : barrier 114140180765 114060902400 4 := block (n:=9) z_4_1_1_1_14_61 (by decide)
private lemma b_4_1_1_1_15 : barrier 114140180765 114060902400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_4_1_1_1_16 : barrier 114140180765 114060902400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_4_1_1_1_1 : certified 114140180765 114060902400 [] := by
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

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [59] := branch (takeCase row_4_1_1_1_1 (takeCase (fun _ => quick 1054906247819 (by decide)) (takeCase (fun _ => quick 12608805018097 (by decide)) (takeCase (fun _ => quick 4142886344927171 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 59] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_4 : certified 1325560218286655 1306281160461200 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 59] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase row_4_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_3 : certified 983480161954615 969251528294400 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 59] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2 : certified 729678829837295 719101199335440 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 59] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 541374615685735 532989487779840 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 59] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 59] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 59] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_4 : certified 1095028006410715 1079985075158880 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 59] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_3 : certified 812440133788595 802730000986368 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 59] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 602778163778635 595601348840640 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 59] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 447222508609955 441454271011968 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 59] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 59] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 59] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3 : certified 671146197477535 662017081589760 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 59] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 497947178773655 492047787265440 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 59] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 369444681025615 364728745574400 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 59] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 59] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 59] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 411347669421715 405742173762528 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 59] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 59] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 59] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 59] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 59] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 59] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 59] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 59] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [31, 59] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 59] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 59] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [31, 59] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 59] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [31, 59] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 59] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 59] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [59] := branch (takeCase (fun _ => quick 137949870829 (by decide)) (takeCase (fun _ => quick 1933909542647 (by decide)) (takeCase (fun _ => quick 807423846802549 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_4 : certified 749229688596805 736999521350400 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 59] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 555880091539565 547796113213440 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 59] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 412427164690645 406448125171200 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 59] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 59] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 59] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 59] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 459205293010945 452897618374656 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 59] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 340700701266185 336618611779464 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 59] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 59] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 59] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 59] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 59] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 59] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 59] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [31, 59] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 59] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 59] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 59] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [31, 59] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 59] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [31, 59] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 59] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [31, 59] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 59] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [31, 59] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 59] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 59] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [59] := branch (takeCase (fun _ => quick 4537929313 (by decide)) (takeCase (fun _ => quick 98875742576147 (by decide)) (takeCase (fun _ => quick 115580539761673 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 314193095218015 309064050647040 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 59] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 59] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 59] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 59] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [31, 59] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 59] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 59] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 59] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [31, 59] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 59] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 59] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [31, 59] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 59] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [31, 59] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 59] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [31, 59] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 59] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 59] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 59] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 59] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [59] := branch (takeCase (fun _ => quick 46111170551461 (by decide)) (takeCase (fun _ => quick 819355321863839 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 59] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 59] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [31, 59] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 59] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 59] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [31, 59] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 59] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 59] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 59] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 59] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 59] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 59] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 59] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 59] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [59] := branch (takeCase (fun _ => quick 369467715148537 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 59] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_8_1_2_1 : certified 1270830968899505 1251048139246080 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 59] := branch (takeCase row_8_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 59] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 59] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1049816887351765 1034320450747392 [59] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 59] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 59] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 59] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 59] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 59] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 59] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 59] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 59] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 718295765030155 705835478261760 [59] := branch (takeCase (fun _ => quick 4385621059084189 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 59] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 59] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 59] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 59] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 59] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 59] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 59] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 59] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 59] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 59] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 59] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 59] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 59] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 59] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 59] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [31, 59] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 59] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 59] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [31, 59] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 59] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 59] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 31, 59] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 59] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 59] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 59] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 59, 65, 69, 93, 95, 115, 155, 177, 195, 247, 285, 295, 299, 345, 403, 437, 465, 589, 713, 741, 767, 885, 897, 1121, 1209, 1235, 1311, 1357, 1495, 1767, 1829, 2015, 2139, 2185, 2301, 2945, 3363, 3565, 3705, 3835, 4071, 4485, 5487, 5605, 5681, 6045, 6555, 6785, 7657, 8835, 9145, 9269, 10695, 11505, 13547, 14573, 16815, 17043, 17641, 20355, 22971, 23777, 25783, 27435, 27807, 28405, 34751, 38285, 40641, 42067, 43719, 46345, 52923, 67735, 71331, 72865, 77349, 85215, 88205, 104253, 114855, 118885, 126201, 128915, 139035, 173755, 176111, 203205, 210335, 218595, 264615, 335179, 356655, 386745, 451763, 521265, 528333, 546871, 631005, 799273, 880555, 1005537, 1355289, 1640613, 1675895, 2258815, 2397819, 2641665, 2734355, 3996365, 5027685, 6776445, 8203065, 10390549, 11989095, 31171647, 51952745]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 155858235 31 31 153799365 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*31^g*59^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*59^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 59 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 155858235 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 59))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 61^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 61^8 ≤ m := by
      rw [show 61^8=61^7*61 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 155858235*61^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 61 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 61) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*59^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (59^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 155858235 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*59^(h-1)*m
  have en : 3*N*m = 155858235*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 59) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (31171647*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 155858235*M = 31171647*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (31171647*M) := (show Odd 31171647 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 59 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (59, 1, false)] 61 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*59^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := caseK
