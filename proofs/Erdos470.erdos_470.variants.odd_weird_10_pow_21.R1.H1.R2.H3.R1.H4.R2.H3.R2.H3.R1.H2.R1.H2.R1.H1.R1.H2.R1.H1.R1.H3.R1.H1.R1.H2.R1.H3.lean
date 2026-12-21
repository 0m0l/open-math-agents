import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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

private def limit (N D : ℕ) := max 49 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*49*(3000000*49) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*49+1) ≤ N*u*(3000000*49) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*49+1) ≤ N*u^2*(3000000*49))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 49 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*49^3*(3000000*49)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*49 ≤ q := by omega
  have pp : 49 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*49 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 49^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<49) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 49^3 ≤ p^a*q^(b-1) := by
      have l : 49^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 49^3=49*49^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 49 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*49+1) ≤ N*p^a*(3000000*49) := by
    have t : D*(u+1)*(3000000*49+1) ≤ N*u*(3000000*49) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*49+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*49 ≤ q-3000000*49 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    49 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 49 n)
    (cap : 10^21 ≤ 3*(N*(49+2*n)^a)*(49+2*n) ∨
      D*(49+2*n)^2 ≤ N*(48+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 49+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (48+2*n) (by omega)
      rw [show 48+2*n+1 = 49+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (48+2*n)^2*x) eq
      have pos : 0 < (48+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-24) (by omega)
  rw [show 49+2*(k-24)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*49^2≤N*48^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*49^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*49^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*49^2) :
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
private lemma z_1_1_1_1_11_49 : safe 41386085 41287680 1 49 48 :=
  scan_sound 41386085 41287680 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_145 : safe 41386085 41287680 1 145 48 :=
  scan_sound 41386085 41287680 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_241 : safe 41386085 41287680 1 241 48 :=
  scan_sound 41386085 41287680 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_337 : safe 41386085 41287680 1 337 48 :=
  scan_sound 41386085 41287680 1 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(1062416077,5),(3,0),(5,0),(7,0),(3,0),(1107351599,5)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_433 : safe 41386085 41287680 1 433 48 :=
  scan_sound 41386085 41287680 1 433 [(155,0),(3,0),(19,0),(2540498407,5),(3,0),(3183083219,5),(5,0),(3,0),(3680800097,5),(11,0),(3,0),(5,0),(2331948697,5),(3,0),(2572158629,5),(1614373903,4),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(2277320447,4),(13,0),(3,0),(5,0),(1561537975,4),(3,0),(1434590243,4),(17,0),(3,0),(7,0),(3262337947,4),(3,0),(4014934439,4),(5,0),(3,0),(2399097077,4),(7,0),(3,0),(5,0),(11,0),(3,0),(1865790041,4),(1851486979,3),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_529 : safe 41386085 41287680 1 529 48 :=
  scan_sound 41386085 41287680 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(3636001237,4),(3,0),(5,0),(3170077675,3),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(235,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(1394277601,3),(3,0),(7,0),(11,0),(3,0),(3339954371,3),(19,0),(3,0),(2062099409,3),(5,0),(3,0),(3412498247,3),(4195267081,3),(3,0),(5,0),(95,0),(3,0),(13,0),(2536962061,3),(3,0),(2206648313,2),(155,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_625 : safe 41386085 41287680 1 625 48 :=
  scan_sound 41386085 41287680 1 625 [(5,0),(3,0),(17,0),(1441259815,2),(3,0),(5,0),(7,0),(3,0),(3720373409,3),(115,0),(3,0),(3232537367,2),(11,0),(3,0),(904408037,2),(5,0),(3,0),(2935647227,2),(4970261341,3),(3,0),(5,0),(23,0),(3,0),(11,0),(1485055105,2),(3,0),(622863821,2),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(951826651,2),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(373766317,2),(3,0),(23,0),(5,0),(3,0),(3906904847,2)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_721 : safe 41386085 41287680 1 721 48 :=
  scan_sound 41386085 41287680 1 721 [(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(2266461973,2),(3,0),(11,0),(1249937707,1),(3,0),(155,0),(5,0),(3,0),(7,0),(235,0),(3,0),(5,0),(4607180797,2),(3,0),(4632704873,2),(7,0),(3,0),(13,0),(3660289057,2),(3,0),(5317809773,2),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(2720411515,1),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(3150744377,1),(935819491,1),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_817 : safe 41386085 41287680 1 817 12 :=
  scan_sound 41386085 41287680 1 817 [(19,0),(3,0),(1103451581,1),(6749205607,2),(3,0),(115,0),(6007501237,2),(3,0),(7,0),(5,0),(3,0),(5287401047,2)] (by decide)
private lemma b_1_1_1_1_11 : barrier 41386085 41287680 1 := block (n:=396) (join (join (join z_1_1_1_1_11_49 z_1_1_1_1_11_145) (join z_1_1_1_1_11_241 z_1_1_1_1_11_337)) (join (join z_1_1_1_1_11_433 z_1_1_1_1_11_529) (join z_1_1_1_1_11_625 (join z_1_1_1_1_11_721 z_1_1_1_1_11_817)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_49 : safe 41386085 41287680 2 49 48 :=
  scan_sound 41386085 41287680 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_145 : safe 41386085 41287680 2 145 48 :=
  scan_sound 41386085 41287680 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_241 : safe 41386085 41287680 2 241 48 :=
  scan_sound 41386085 41287680 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_337 : safe 41386085 41287680 2 337 48 :=
  scan_sound 41386085 41287680 2 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(240464207881,0),(3,0),(5,0),(7,0),(3,0),(429797585281,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_433 : safe 41386085 41287680 2 433 48 :=
  scan_sound 41386085 41287680 2 433 [(340887016129,0),(3,0),(19,0),(155,0),(3,0),(388301076937,0),(5,0),(3,0),(1138964050849,0),(11,0),(3,0),(5,0),(326545569361,0),(3,0),(955936153657,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(44646579937,0),(13,0),(3,0),(5,0),(221069941681,0),(3,0),(73268103337,0),(17,0),(3,0),(7,0),(82341800377,0),(3,0),(65,0),(5,0),(3,0),(189621149785,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_529 : safe 41386085 41287680 2 529 48 :=
  scan_sound 41386085 41287680 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(402123966745,0),(3,0),(5,0),(1625993148313,0),(3,0),(19,0),(7,0),(3,0),(2021568689785,0),(13,0),(3,0),(155,0),(5,0),(3,0),(2566400739697,0),(637068029641,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(560713640041,0),(19,0),(3,0),(1220796819841,0),(5,0),(3,0),(1219316702353,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(262650589321,0),(3,0),(1002144515857,0),(95,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_625 : safe 41386085 41287680 2 625 48 :=
  scan_sound 41386085 41287680 2 625 [(5,0),(3,0),(17,0),(1414017749713,0),(3,0),(5,0),(7,0),(3,0),(1365178782241,0),(2438472193369,0),(3,0),(101122340593,0),(11,0),(3,0),(1235,0),(5,0),(3,0),(65,0),(1137142782889,0),(3,0),(5,0),(23,0),(3,0),(11,0),(3571896727009,0),(3,0),(3679130252809,0),(7,0),(3,0),(3009713610793,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(2577853775065,0),(19,0),(3,0),(7,0),(2814240726217,0),(3,0),(23,0),(5,0),(3,0),(1576416603073,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_721 : safe 41386085 41287680 2 721 48 :=
  scan_sound 41386085 41287680 2 721 [(7,0),(3,0),(5,0),(2901822522769,0),(3,0),(17,0),(95,0),(3,0),(11,0),(4066140850969,0),(3,0),(1988981247409,0),(5,0),(3,0),(7,0),(2739184327681,0),(3,0),(5,0),(65,0),(3,0),(2708512162801,0),(7,0),(3,0),(13,0),(155,0),(3,0),(1010741260873,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(2583308814073,0),(3,0),(7,0),(13,0),(3,0),(1599560052505,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(155,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_817 : safe 41386085 41287680 2 817 12 :=
  scan_sound 41386085 41287680 2 817 [(19,0),(3,0),(1387325657449,0),(3845277601873,0),(3,0),(555867707593,0),(4305134251993,0),(3,0),(7,0),(5,0),(3,0),(2474392091761,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 41386085 41287680 2 := block (n:=396) (join (join (join z_1_1_1_1_12_49 z_1_1_1_1_12_145) (join z_1_1_1_1_12_241 z_1_1_1_1_12_337)) (join (join z_1_1_1_1_12_433 z_1_1_1_1_12_529) (join z_1_1_1_1_12_625 (join z_1_1_1_1_12_721 z_1_1_1_1_12_817)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_49 : safe 41386085 41287680 3 49 48 :=
  scan_sound 41386085 41287680 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_145 : safe 41386085 41287680 3 145 48 :=
  scan_sound 41386085 41287680 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_241 : safe 41386085 41287680 3 241 48 :=
  scan_sound 41386085 41287680 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_337 : safe 41386085 41287680 3 337 48 :=
  scan_sound 41386085 41287680 3 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(65,0),(3,0),(5,0),(7,0),(3,0),(417229228882895,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_433 : safe 41386085 41287680 3 433 48 :=
  scan_sound 41386085 41287680 3 433 [(155,0),(3,0),(19,0),(419796938940727,0),(3,0),(313166611195979,0),(5,0),(3,0),(549519896406497,0),(11,0),(3,0),(5,0),(69196732290121,0),(3,0),(68598348487709,0),(65,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(631791361382207,0),(13,0),(3,0),(5,0),(65386768822951,0),(3,0),(695263644542651,0),(17,0),(3,0),(7,0),(65,0),(3,0),(271330903695479,0),(5,0),(3,0),(566731081558157,0),(7,0),(3,0),(5,0),(11,0),(3,0),(798429275247497,0),(925137983751259,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_529 : safe 41386085 41287680 3 529 48 :=
  scan_sound 41386085 41287680 3 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(303365404353811,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(235,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(65,0),(3,0),(7,0),(11,0),(3,0),(1183330220388251,0),(19,0),(3,0),(65,0),(5,0),(3,0),(689781031458647,0),(612836677415065,0),(3,0),(5,0),(95,0),(3,0),(13,0),(121892248076629,0),(3,0),(430975721355881,0),(2015,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_625 : safe 41386085 41287680 3 625 48 :=
  scan_sound 41386085 41287680 3 625 [(5,0),(3,0),(17,0),(908935841963767,0),(3,0),(5,0),(7,0),(3,0),(134342528204705,0),(115,0),(3,0),(1750502035259591,0),(11,0),(3,0),(1030530987226589,0),(5,0),(3,0),(861816048377027,0),(902610424931269,0),(3,0),(5,0),(23,0),(3,0),(11,0),(2396861414845249,0),(3,0),(1613239880481941,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(2453872989093475,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(2509906515690037,0),(3,0),(23,0),(5,0),(3,0),(1238082048920687,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_721 : safe 41386085 41287680 3 721 48 :=
  scan_sound 41386085 41287680 3 721 [(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(65,0),(3,0),(11,0),(514245884530387,0),(3,0),(155,0),(5,0),(3,0),(7,0),(235,0),(3,0),(5,0),(2729117109984421,0),(3,0),(3263347942756025,0),(7,0),(3,0),(13,0),(484998016781857,0),(3,0),(2007021918739829,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(2841080457118531,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(69494974027817,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_817 : safe 41386085 41287680 3 817 12 :=
  scan_sound 41386085 41287680 3 817 [(19,0),(3,0),(3769477571102693,0),(2484906429684919,0),(3,0),(1495,0),(3501422725281997,0),(3,0),(7,0),(5,0),(3,0),(933126821883527,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 41386085 41287680 3 := block (n:=396) (join (join (join z_1_1_1_1_13_49 z_1_1_1_1_13_145) (join z_1_1_1_1_13_241 z_1_1_1_1_13_337)) (join (join z_1_1_1_1_13_433 z_1_1_1_1_13_529) (join z_1_1_1_1_13_625 (join z_1_1_1_1_13_721 z_1_1_1_1_13_817)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_49 : safe 41386085 41287680 4 49 48 :=
  scan_sound 41386085 41287680 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_145 : safe 41386085 41287680 4 145 48 :=
  scan_sound 41386085 41287680 4 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_241 : safe 41386085 41287680 4 241 48 :=
  scan_sound 41386085 41287680 4 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_337 : safe 41386085 41287680 4 337 23 :=
  scan_sound 41386085 41287680 4 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 41386085 41287680 4 := block (n:=167) (join (join z_1_1_1_1_14_49 z_1_1_1_1_14_145) (join z_1_1_1_1_14_241 z_1_1_1_1_14_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_49 : safe 41386085 41287680 5 49 47 :=
  scan_sound 41386085 41287680 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 41386085 41287680 5 := block (n:=47) z_1_1_1_1_15_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_49 : safe 41386085 41287680 6 49 11 :=
  scan_sound 41386085 41287680 6 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 41386085 41287680 6 := block (n:=11) z_1_1_1_1_16_49 (by decide)
private lemma row_1_1_1_1_1 : certified 41386085 41287680 [] := by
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
private lemma z_1_1_1_1_21_49 : safe 1945145995 1941381120 1 49 48 :=
  scan_sound 1945145995 1941381120 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_145 : safe 1945145995 1941381120 1 145 48 :=
  scan_sound 1945145995 1941381120 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_241 : safe 1945145995 1941381120 1 241 48 :=
  scan_sound 1945145995 1941381120 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_337 : safe 1945145995 1941381120 1 337 48 :=
  scan_sound 1945145995 1941381120 1 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_433 : safe 1945145995 1941381120 1 433 48 :=
  scan_sound 1945145995 1941381120 1 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(49433906167,0),(141863965037,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_529 : safe 1945145995 1941381120 1 529 48 :=
  scan_sound 1945145995 1941381120 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(162485928251,0),(3,0),(5,0),(167218439429,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(235,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(156926722031,0),(3,0),(7,0),(11,0),(3,0),(114511595437,0),(19,0),(3,0),(104328977407,0),(5,0),(3,0),(119879351401,0),(108081507143,0),(3,0),(5,0),(95,0),(3,0),(13,0),(16821805187,0),(3,0),(117367539799,0),(155,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_625 : safe 1945145995 1941381120 1 625 48 :=
  scan_sound 1945145995 1941381120 1 625 [(5,0),(3,0),(17,0),(229212076169,0),(3,0),(5,0),(7,0),(3,0),(56130937903,0),(115,0),(3,0),(155346383257,0),(11,0),(3,0),(13654367275,0),(5,0),(3,0),(33489449461,0),(158827773491,0),(3,0),(5,0),(23,0),(3,0),(11,0),(233376401999,0),(3,0),(146889891523,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(203969092373,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(50689384931,0),(3,0),(23,0),(5,0),(3,0),(237188608801,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_721 : safe 1945145995 1941381120 1 721 48 :=
  scan_sound 1945145995 1941381120 1 721 [(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(11810277371,0),(3,0),(11,0),(251039656901,0),(3,0),(155,0),(5,0),(3,0),(7,0),(235,0),(3,0),(5,0),(11065518995,0),(3,0),(144044770279,0),(7,0),(3,0),(13,0),(178490838191,0),(3,0),(278637572131,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(55998514805,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(193826056471,0),(13430149517,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_817 : safe 1945145995 1941381120 1 817 48 :=
  scan_sound 1945145995 1941381120 1 817 [(19,0),(3,0),(71110738387,0),(70010407241,0),(3,0),(115,0),(186901753691,0),(3,0),(7,0),(5,0),(3,0),(81866496601,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(12851720435,0),(3,0),(65,0),(243316668221,0),(3,0),(101207284657,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(294814467083,0),(3,0),(329093324575,0),(65,0),(3,0),(220230891913,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(207158769389,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_913 : safe 1945145995 1941381120 1 913 48 :=
  scan_sound 1945145995 1941381120 1 913 [(11,0),(3,0),(7,0),(115,0),(3,0),(13,0),(5,0),(3,0),(155,0),(7,0),(3,0),(5,0),(181737228695,0),(3,0),(358951181899,0),(23,0),(3,0),(92092318741,0),(13,0),(3,0),(196762668199,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(163259034329,0),(3,0),(201198185773,0),(7,0),(3,0),(147835004287,0),(11,0),(3,0),(2643205609,0),(5,0),(3,0),(23,0),(155,0),(3,0),(5,0),(284961961475,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_1009 : safe 1945145995 1941381120 1 1009 12 :=
  scan_sound 1945145995 1941381120 1 1009 [(144982038431,0),(3,0),(65,0),(5,0),(3,0),(281852649181,0),(53254997531,0),(3,0),(5,0),(13,0),(3,0),(251953914649,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 1945145995 1941381120 1 := block (n:=492) (join (join (join z_1_1_1_1_21_49 z_1_1_1_1_21_145) (join z_1_1_1_1_21_241 (join z_1_1_1_1_21_337 z_1_1_1_1_21_433))) (join (join z_1_1_1_1_21_529 (join z_1_1_1_1_21_625 z_1_1_1_1_21_721)) (join z_1_1_1_1_21_817 (join z_1_1_1_1_21_913 z_1_1_1_1_21_1009)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_49 : safe 1945145995 1941381120 2 49 48 :=
  scan_sound 1945145995 1941381120 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_145 : safe 1945145995 1941381120 2 145 48 :=
  scan_sound 1945145995 1941381120 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_241 : safe 1945145995 1941381120 2 241 48 :=
  scan_sound 1945145995 1941381120 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_337 : safe 1945145995 1941381120 2 337 48 :=
  scan_sound 1945145995 1941381120 2 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_433 : safe 1945145995 1941381120 2 433 48 :=
  scan_sound 1945145995 1941381120 2 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_529 : safe 1945145995 1941381120 2 529 48 :=
  scan_sound 1945145995 1941381120 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(86361797603639,0),(3,0),(5,0),(92198316509879,0),(3,0),(19,0),(7,0),(3,0),(10504684937687,0),(13,0),(3,0),(155,0),(5,0),(3,0),(2487042386015,0),(91756420246151,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(106696597095143,0),(19,0),(3,0),(106309363381583,0),(5,0),(3,0),(131773210017599,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(145939509646535,0),(3,0),(4130207014079,0),(95,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_625 : safe 1945145995 1941381120 2 625 48 :=
  scan_sound 1945145995 1941381120 2 625 [(5,0),(3,0),(17,0),(116171318500607,0),(3,0),(5,0),(7,0),(3,0),(157719914729135,0),(45761943967991,0),(3,0),(71431068963551,0),(11,0),(3,0),(1235,0),(5,0),(3,0),(65,0),(158617909334951,0),(3,0),(5,0),(23,0),(3,0),(11,0),(99631073908463,0),(3,0),(164462622066503,0),(7,0),(3,0),(133354679605031,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(95881692735863,0),(19,0),(3,0),(7,0),(37150199315591,0),(3,0),(23,0),(5,0),(3,0),(104702863509263,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_721 : safe 1945145995 1941381120 2 721 48 :=
  scan_sound 1945145995 1941381120 2 721 [(7,0),(3,0),(5,0),(205023041627711,0),(3,0),(17,0),(95,0),(3,0),(11,0),(33484058636087,0),(3,0),(136546515171359,0),(5,0),(3,0),(7,0),(90127712103119,0),(3,0),(5,0),(65,0),(3,0),(216628939306463,0),(7,0),(3,0),(13,0),(155,0),(3,0),(203497751797511,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(70452394842455,0),(3,0),(7,0),(13,0),(3,0),(73415610198839,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(155,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_817 : safe 1945145995 1941381120 2 817 48 :=
  scan_sound 1945145995 1941381120 2 817 [(19,0),(3,0),(144119525657063,0),(244475554322303,0),(3,0),(19230790615175,0),(168728880490103,0),(3,0),(7,0),(5,0),(3,0),(271298133312863,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(151180952146727,0),(3,0),(279829360031903,0),(284916324600647,0),(3,0),(90492421016303,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(235504158745175,0),(3,0),(95,0),(77430512061335,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(7682403630695,0),(3,0),(22836016354703,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_913 : safe 1945145995 1941381120 2 913 48 :=
  scan_sound 1945145995 1941381120 2 913 [(11,0),(3,0),(7,0),(1235,0),(3,0),(13,0),(5,0),(3,0),(322359153015023,0),(7,0),(3,0),(5,0),(129395130215231,0),(3,0),(131607058163927,0),(23,0),(3,0),(302749038408983,0),(13,0),(3,0),(19045907768159,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(230214014966879,0),(3,0),(65,0),(7,0),(3,0),(302341253699663,0),(11,0),(3,0),(189303976162367,0),(5,0),(3,0),(23,0),(65,0),(3,0),(5,0),(2015,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_1009 : safe 1945145995 1941381120 2 1009 12 :=
  scan_sound 1945145995 1941381120 2 1009 [(42664786388111,0),(3,0),(228686351235431,0),(5,0),(3,0),(138742975518983,0),(228948605448695,0),(3,0),(5,0),(13,0),(3,0),(193983187490783,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 1945145995 1941381120 2 := block (n:=492) (join (join (join z_1_1_1_1_22_49 z_1_1_1_1_22_145) (join z_1_1_1_1_22_241 (join z_1_1_1_1_22_337 z_1_1_1_1_22_433))) (join (join z_1_1_1_1_22_529 (join z_1_1_1_1_22_625 z_1_1_1_1_22_721)) (join z_1_1_1_1_22_817 (join z_1_1_1_1_22_913 z_1_1_1_1_22_1009)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_49 : safe 1945145995 1941381120 3 49 48 :=
  scan_sound 1945145995 1941381120 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_145 : safe 1945145995 1941381120 3 145 48 :=
  scan_sound 1945145995 1941381120 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_241 : safe 1945145995 1941381120 3 241 48 :=
  scan_sound 1945145995 1941381120 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_337 : safe 1945145995 1941381120 3 337 48 :=
  scan_sound 1945145995 1941381120 3 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_433 : safe 1945145995 1941381120 3 433 48 :=
  scan_sound 1945145995 1941381120 3 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(31215268549001671,0),(47552134981003157,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_529 : safe 1945145995 1941381120 3 529 48 :=
  scan_sound 1945145995 1941381120 3 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(740451946818653,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0),(3,0),(235,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(65,0),(3,0),(7,0),(11,0),(3,0),(8695151933841493,0),(19,0),(3,0),(65,0),(5,0),(3,0),(69178409640749401,0),(32246157059449271,0),(3,0),(5,0),(95,0),(3,0),(13,0),(12494500802433467,0),(3,0),(72319550655066343,0),(2015,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_625 : safe 1945145995 1941381120 3 625 10 :=
  scan_sound 1945145995 1941381120 3 625 [(5,0),(3,0),(17,0),(18781346202637241,0),(3,0),(5,0),(7,0),(3,0),(80975647179716911,0),(115,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 1945145995 1941381120 3 := block (n:=298) (join (join z_1_1_1_1_23_49 (join z_1_1_1_1_23_145 z_1_1_1_1_23_241)) (join (join z_1_1_1_1_23_337 z_1_1_1_1_23_433) (join z_1_1_1_1_23_529 z_1_1_1_1_23_625))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_49 : safe 1945145995 1941381120 4 49 48 :=
  scan_sound 1945145995 1941381120 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_145 : safe 1945145995 1941381120 4 145 16 :=
  scan_sound 1945145995 1941381120 4 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 1945145995 1941381120 4 := block (n:=64) (join z_1_1_1_1_24_49 z_1_1_1_1_24_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_49 : safe 1945145995 1941381120 5 49 13 :=
  scan_sound 1945145995 1941381120 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 1945145995 1941381120 5 := block (n:=13) z_1_1_1_1_25_49 (by decide)
private lemma b_1_1_1_1_26 : barrier 1945145995 1941381120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 1945145995 1941381120 [] := by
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

private lemma row_1_1_1_1 : certified 880555 860160 [47] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 34518492752353 (by decide)) (takeCase (fun _ => quick 1099260404212463 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_49 : safe 1282968635 1281208320 1 49 48 :=
  scan_sound 1282968635 1281208320 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_145 : safe 1282968635 1281208320 1 145 48 :=
  scan_sound 1282968635 1281208320 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_241 : safe 1282968635 1281208320 1 241 48 :=
  scan_sound 1282968635 1281208320 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_337 : safe 1282968635 1281208320 1 337 48 :=
  scan_sound 1282968635 1281208320 1 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_433 : safe 1282968635 1281208320 1 433 48 :=
  scan_sound 1282968635 1281208320 1 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_529 : safe 1282968635 1281208320 1 529 48 :=
  scan_sound 1282968635 1281208320 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_625 : safe 1282968635 1281208320 1 625 48 :=
  scan_sound 1282968635 1281208320 1 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_721 : safe 1282968635 1281208320 1 721 48 :=
  scan_sound 1282968635 1281208320 1 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(88116925003,0),(3,0),(11,0),(184959182197,0),(3,0),(155,0),(5,0),(3,0),(7,0),(235,0),(3,0),(5,0),(82508999779,0),(3,0),(176338573175,0),(7,0),(3,0),(13,0),(168350303167,0),(3,0),(81248692211,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(53264921893,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(180741147047,0),(190423129789,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_817 : safe 1282968635 1281208320 1 817 48 :=
  scan_sound 1282968635 1281208320 1 817 [(19,0),(3,0),(144773602979,0),(124332810937,0),(3,0),(115,0),(55631823787,0),(3,0),(7,0),(5,0),(3,0),(26992902857,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(215507827651,0),(3,0),(65,0),(189326969197,0),(3,0),(89151192737,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(162353663323,0),(3,0),(217616822063,0),(65,0),(3,0),(89623219961,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(17624903197,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_913 : safe 1282968635 1281208320 1 913 48 :=
  scan_sound 1282968635 1281208320 1 913 [(11,0),(3,0),(7,0),(115,0),(3,0),(13,0),(5,0),(3,0),(155,0),(7,0),(3,0),(5,0),(55043441191,0),(3,0),(1104913307,0),(23,0),(3,0),(203288008901,0),(13,0),(3,0),(98169754679,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(54484765513,0),(3,0),(167216709725,0),(7,0),(3,0),(232611721103,0),(11,0),(3,0),(138677464409,0),(5,0),(3,0),(23,0),(155,0),(3,0),(5,0),(253328576467,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_1009 : safe 1282968635 1281208320 1 1009 48 :=
  scan_sound 1282968635 1281208320 1 1009 [(235600519087,0),(3,0),(65,0),(5,0),(3,0),(76405176077,0),(21485547115,0),(3,0),(5,0),(13,0),(3,0),(68868013961,0),(235,0),(3,0),(17,0),(65,0),(3,0),(7,0),(5,0),(3,0),(6251316887,0),(195694901293,0),(3,0),(5,0),(7,0),(3,0),(237402368531,0),(95,0),(3,0),(11,0),(215152291867,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(9028944769,0),(3,0),(65,0),(160966556467,0),(3,0),(35089829063,0),(7,0),(3,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_1105 : safe 1282968635 1281208320 1 1105 48 :=
  scan_sound 1282968635 1281208320 1 1105 [(5,0),(3,0),(101792310467,0),(11,0),(3,0),(5,0),(65,0),(3,0),(19,0),(99161094901,0),(3,0),(7,0),(184233350887,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(170199139265,0),(201028494655,0),(3,0),(13,0),(19,0),(3,0),(174019065629,0),(5,0),(3,0),(7,0),(125862927013,0),(3,0),(5,0),(11,0),(3,0),(256391284235,0),(7,0),(3,0),(247880800565,0),(29,0),(3,0),(279963153191,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_1201 : safe 1282968635 1281208320 1 1201 48 :=
  scan_sound 1282968635 1281208320 1 1201 [(205867153519,0),(3,0),(5,0),(17,0),(3,0),(7,0),(149174810923,0),(3,0),(112877208959,0),(23,0),(3,0),(178251504713,0),(5,0),(3,0),(34445966267,0),(47819063569,0),(3,0),(5,0),(122781722947,0),(3,0),(17,0),(11,0),(3,0),(29,0),(156307741087,0),(3,0),(7,0),(5,0),(3,0),(135867428477,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(89454143339,0),(176348275777,0),(3,0),(246025867925,0),(5,0),(3,0),(166943052167,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_1297 : safe 1282968635 1281208320 1 1297 48 :=
  scan_sound 1282968635 1281208320 1 1297 [(284634818767,0),(3,0),(155,0),(256538532505,0),(3,0),(110583783725,0),(7,0),(3,0),(13,0),(5,0),(3,0),(120140543657,0),(236811832231,0),(3,0),(5,0),(237337631089,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(48757006607,0),(29,0),(3,0),(95,0),(37,0),(3,0),(330041426123,0),(5,0),(3,0),(7,0),(195734785363,0),(3,0),(5,0),(19,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_1393 : safe 1282968635 1281208320 1 1393 33 :=
  scan_sound 1282968635 1281208320 1 1393 [(7,0),(3,0),(11,0),(85781721337,0),(3,0),(23,0),(5,0),(3,0),(235,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(54991944145,0),(3,0),(85330375589,0),(65,0),(3,0),(152798994455,0),(5,0),(3,0),(176855109857,0),(11,0),(3,0),(5,0),(350752087849,0),(3,0),(39302206781,0),(236360553883,0),(3,0),(31,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 1282968635 1281208320 1 := block (n:=705) (join (join (join z_1_1_1_2_11_49 (join z_1_1_1_2_11_145 z_1_1_1_2_11_241)) (join (join z_1_1_1_2_11_337 z_1_1_1_2_11_433) (join z_1_1_1_2_11_529 z_1_1_1_2_11_625))) (join (join (join z_1_1_1_2_11_721 z_1_1_1_2_11_817) (join z_1_1_1_2_11_913 z_1_1_1_2_11_1009)) (join (join z_1_1_1_2_11_1105 z_1_1_1_2_11_1201) (join z_1_1_1_2_11_1297 z_1_1_1_2_11_1393)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_49 : safe 1282968635 1281208320 2 49 48 :=
  scan_sound 1282968635 1281208320 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_145 : safe 1282968635 1281208320 2 145 48 :=
  scan_sound 1282968635 1281208320 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_241 : safe 1282968635 1281208320 2 241 48 :=
  scan_sound 1282968635 1281208320 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_337 : safe 1282968635 1281208320 2 337 48 :=
  scan_sound 1282968635 1281208320 2 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_433 : safe 1282968635 1281208320 2 433 48 :=
  scan_sound 1282968635 1281208320 2 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_529 : safe 1282968635 1281208320 2 529 48 :=
  scan_sound 1282968635 1281208320 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_625 : safe 1282968635 1281208320 2 625 48 :=
  scan_sound 1282968635 1281208320 2 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_721 : safe 1282968635 1281208320 2 721 48 :=
  scan_sound 1282968635 1281208320 2 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(95,0),(3,0),(11,0),(54966262664647,0),(3,0),(24125510125615,0),(5,0),(3,0),(7,0),(133965627129823,0),(3,0),(5,0),(65,0),(3,0),(103578699790831,0),(7,0),(3,0),(13,0),(155,0),(3,0),(134103663501463,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(110055104062951,0),(3,0),(7,0),(13,0),(3,0),(40499319818695,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(155,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_817 : safe 1282968635 1281208320 2 817 48 :=
  scan_sound 1282968635 1281208320 2 817 [(19,0),(3,0),(120678097485175,0),(81389937369487,0),(3,0),(14661245663767,0),(118997860069639,0),(3,0),(7,0),(5,0),(3,0),(45680290726255,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(102817587716791,0),(3,0),(21082996973743,0),(149418410363095,0),(3,0),(91657227501055,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(6238132776679,0),(3,0),(95,0),(160820209632295,0),(3,0),(65,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(76376152254967,0),(3,0),(796381654687,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_913 : safe 1282968635 1281208320 2 913 48 :=
  scan_sound 1282968635 1281208320 2 913 [(11,0),(3,0),(7,0),(1235,0),(3,0),(13,0),(5,0),(3,0),(192229494926335,0),(7,0),(3,0),(5,0),(55458728954191,0),(3,0),(106979795225959,0),(23,0),(3,0),(168962779903399,0),(13,0),(3,0),(57329173913455,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(107109908457583,0),(3,0),(65,0),(7,0),(3,0),(234187665175903,0),(11,0),(3,0),(226857648075343,0),(5,0),(3,0),(23,0),(65,0),(3,0),(5,0),(2015,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_1009 : safe 1282968635 1281208320 2 1009 48 :=
  scan_sound 1282968635 1281208320 2 1009 [(145260110196127,0),(3,0),(235927583806711,0),(5,0),(3,0),(257352483728023,0),(113027170727047,0),(3,0),(5,0),(13,0),(3,0),(81539981810671,0),(95,0),(3,0),(17,0),(112863659953567,0),(3,0),(7,0),(5,0),(3,0),(65,0),(68856702536023,0),(3,0),(5,0),(7,0),(3,0),(94320211817431,0),(140664403823023,0),(3,0),(11,0),(65,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(160968514140223,0),(3,0),(42660164500999,0),(76103037175063,0),(3,0),(86049904867471,0),(7,0),(3,0),(217693498422559,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_1105 : safe 1282968635 1281208320 2 1105 48 :=
  scan_sound 1282968635 1281208320 2 1105 [(5,0),(3,0),(95,0),(11,0),(3,0),(5,0),(300113631382087,0),(3,0),(19,0),(147108835124935,0),(3,0),(7,0),(188308745803471,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(95,0),(65,0),(3,0),(13,0),(19,0),(3,0),(22663340929015,0),(5,0),(3,0),(7,0),(337419135233767,0),(3,0),(5,0),(11,0),(3,0),(32795797033159,0),(7,0),(3,0),(113659055980615,0),(29,0),(3,0),(347919612930895,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_1201 : safe 1282968635 1281208320 2 1201 48 :=
  scan_sound 1282968635 1281208320 2 1201 [(293431405950751,0),(3,0),(5,0),(17,0),(3,0),(7,0),(359905499006983,0),(3,0),(320233179945535,0),(23,0),(3,0),(95,0),(5,0),(3,0),(274581887017639,0),(65,0),(3,0),(5,0),(388709221982647,0),(3,0),(17,0),(11,0),(3,0),(29,0),(342900640845439,0),(3,0),(7,0),(5,0),(3,0),(234674230800439,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(65,0),(315529983747775,0),(3,0),(65,0),(5,0),(3,0),(27102164243983,0),(368052274911991,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_1297 : safe 1282968635 1281208320 2 1297 48 :=
  scan_sound 1282968635 1281208320 2 1297 [(135123689439199,0),(3,0),(60781217977399,0),(1235,0),(3,0),(155,0),(7,0),(3,0),(13,0),(5,0),(3,0),(147232874665903,0),(188491926721615,0),(3,0),(5,0),(155,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(65,0),(29,0),(3,0),(423294931695439,0),(37,0),(3,0),(196318033581127,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(19,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_1393 : safe 1282968635 1281208320 2 1393 33 :=
  scan_sound 1282968635 1281208320 2 1393 [(7,0),(3,0),(11,0),(320805775423759,0),(3,0),(23,0),(5,0),(3,0),(290908524272575,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(51701649263263,0),(3,0),(177818834498791,0),(447027763460407,0),(3,0),(65,0),(5,0),(3,0),(65,0),(11,0),(3,0),(5,0),(280527338491567,0),(3,0),(2945,0),(183037899518311,0),(3,0),(31,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 1282968635 1281208320 2 := block (n:=705) (join (join (join z_1_1_1_2_12_49 (join z_1_1_1_2_12_145 z_1_1_1_2_12_241)) (join (join z_1_1_1_2_12_337 z_1_1_1_2_12_433) (join z_1_1_1_2_12_529 z_1_1_1_2_12_625))) (join (join (join z_1_1_1_2_12_721 z_1_1_1_2_12_817) (join z_1_1_1_2_12_913 z_1_1_1_2_12_1009)) (join (join z_1_1_1_2_12_1105 z_1_1_1_2_12_1201) (join z_1_1_1_2_12_1297 z_1_1_1_2_12_1393)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_49 : safe 1282968635 1281208320 3 49 48 :=
  scan_sound 1282968635 1281208320 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_145 : safe 1282968635 1281208320 3 145 48 :=
  scan_sound 1282968635 1281208320 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_241 : safe 1282968635 1281208320 3 241 48 :=
  scan_sound 1282968635 1281208320 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_337 : safe 1282968635 1281208320 3 337 48 :=
  scan_sound 1282968635 1281208320 3 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_433 : safe 1282968635 1281208320 3 433 48 :=
  scan_sound 1282968635 1281208320 3 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_529 : safe 1282968635 1281208320 3 529 48 :=
  scan_sound 1282968635 1281208320 3 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_625 : safe 1282968635 1281208320 3 625 45 :=
  scan_sound 1282968635 1281208320 3 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 1282968635 1281208320 3 := block (n:=333) (join (join z_1_1_1_2_13_49 (join z_1_1_1_2_13_145 z_1_1_1_2_13_241)) (join (join z_1_1_1_2_13_337 z_1_1_1_2_13_433) (join z_1_1_1_2_13_529 z_1_1_1_2_13_625))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_49 : safe 1282968635 1281208320 4 49 48 :=
  scan_sound 1282968635 1281208320 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_145 : safe 1282968635 1281208320 4 145 24 :=
  scan_sound 1282968635 1281208320 4 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 1282968635 1281208320 4 := block (n:=72) (join z_1_1_1_2_14_49 z_1_1_1_2_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_49 : safe 1282968635 1281208320 5 49 16 :=
  scan_sound 1282968635 1281208320 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 1282968635 1281208320 5 := block (n:=16) z_1_1_1_2_15_49 (by decide)
private lemma b_1_1_1_2_16 : barrier 1282968635 1281208320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 1282968635 1281208320 [] := by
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

private lemma row_1_1_1_2 : certified 27297205 26691840 [47] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 3136721009 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 154520026801663 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2015 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [47] := branch (takeCase (fun _ => quick 233036276863 (by decide)) (takeCase (fun _ => quick 1798941162929 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 1235 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [47] := branch (takeCase (fun _ => quick 11578745374783 (by decide)) (takeCase (fun _ => quick 8149232583565553 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_7 : certified 781495803822955 764190369546240 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 47] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase row_1_1_1_7 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_49 : safe 951879955 951336960 1 49 48 :=
  scan_sound 951879955 951336960 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_145 : safe 951879955 951336960 1 145 48 :=
  scan_sound 951879955 951336960 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_241 : safe 951879955 951336960 1 241 48 :=
  scan_sound 951879955 951336960 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_337 : safe 951879955 951336960 1 337 48 :=
  scan_sound 951879955 951336960 1 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_433 : safe 951879955 951336960 1 433 48 :=
  scan_sound 951879955 951336960 1 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_529 : safe 951879955 951336960 1 529 48 :=
  scan_sound 951879955 951336960 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_625 : safe 951879955 951336960 1 625 48 :=
  scan_sound 951879955 951336960 1 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_721 : safe 951879955 951336960 1 721 48 :=
  scan_sound 951879955 951336960 1 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_817 : safe 951879955 951336960 1 817 48 :=
  scan_sound 951879955 951336960 1 817 [(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_913 : safe 951879955 951336960 1 913 48 :=
  scan_sound 951879955 951336960 1 913 [(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1009 : safe 951879955 951336960 1 1009 48 :=
  scan_sound 951879955 951336960 1 1009 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1105 : safe 951879955 951336960 1 1105 48 :=
  scan_sound 951879955 951336960 1 1105 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1201 : safe 951879955 951336960 1 1201 48 :=
  scan_sound 951879955 951336960 1 1201 [(0,0),(3,0),(5,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1297 : safe 951879955 951336960 1 1297 48 :=
  scan_sound 951879955 951336960 1 1297 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(19,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1393 : safe 951879955 951336960 1 1393 48 :=
  scan_sound 951879955 951336960 1 1393 [(7,0),(3,0),(11,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(31,0),(0,0),(3,0),(7,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1489 : safe 951879955 951336960 1 1489 48 :=
  scan_sound 951879955 951336960 1 1489 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17,0),(3,0),(37,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(29,0),(3,0),(23,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1585 : safe 951879955 951336960 1 1585 48 :=
  scan_sound 951879955 951336960 1 1585 [(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(23,0),(3,0),(0,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1681 : safe 951879955 951336960 1 1681 48 :=
  scan_sound 951879955 951336960 1 1681 [(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(5,0),(3,0),(37,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(206949219167,0),(3,0),(7,0),(189898053209,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1777 : safe 951879955 951336960 1 1777 48 :=
  scan_sound 951879955 951336960 1 1777 [(308474891255,0),(3,0),(13,0),(171970296305,0),(3,0),(148242628069,0),(301839755219,0),(3,0),(11,0),(5,0),(3,0),(7,0),(276662469647,0),(3,0),(5,0),(13,0),(3,0),(216879770173,0),(7,0),(3,0),(23,0),(17,0),(3,0),(95,0),(5,0),(3,0),(31,0),(110741389985,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(124074685489,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(95,0),(3,0),(5,0),(140222431541,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1873 : safe 951879955 951336960 1 1873 48 :=
  scan_sound 951879955 951336960 1 1873 [(245010104663,0),(3,0),(268590401899,0),(235,0),(3,0),(7,0),(5,0),(3,0),(86550562279,0),(31,0),(3,0),(5,0),(7,0),(3,0),(323675311171,0),(11,0),(3,0),(28645020829,0),(23,0),(3,0),(129883454719,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(115,0),(307809872483,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(65,0),(116690719001,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_1969 : safe 951879955 951336960 1 1969 48 :=
  scan_sound 951879955 951336960 1 1969 [(11,0),(3,0),(235,0),(5,0),(3,0),(315515590309,0),(7,0),(3,0),(5,0),(102824970989,0),(3,0),(11,0),(150750917327,0),(3,0),(208440405667,0),(23321842889,0),(3,0),(272892028669,0),(5,0),(3,0),(7,0),(152282556101,0),(3,0),(5,0),(207645729383,0),(3,0),(43,0),(7,0),(3,0),(65,0),(594105539,0),(3,0),(19,0),(5,0),(3,0),(181528109809,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(65,0),(3,0),(11,0),(29,0),(3,0),(83479472905,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_2065 : safe 951879955 951336960 1 2065 48 :=
  scan_sound 951879955 951336960 1 2065 [(5,0),(3,0),(115,0),(19,0),(3,0),(5,0),(31,0),(3,0),(136538980519,0),(244961503565,0),(3,0),(248450878369,0),(95,0),(3,0),(7,0),(5,0),(3,0),(132790640989,0),(11,0),(3,0),(5,0),(7,0),(3,0),(334440999097,0),(296452760519,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(319217162839,0),(65,0),(3,0),(5,0),(36985194719,0),(3,0),(334374502195,0),(351022607321,0),(3,0),(19,0),(7,0),(3,0),(185783117935,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_2161 : safe 951879955 951336960 1 2161 48 :=
  scan_sound 951879955 951336960 1 2161 [(5405,0),(3,0),(5,0),(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(356849201069,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(95,0),(3,0),(115,0),(47,0),(3,0),(2863167931,0),(5,0),(3,0),(7,0),(221352980867,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(201136831891,0),(24588215609,0),(3,0),(208072408045,0),(5,0),(3,0),(13,0),(1519223477,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_2257 : safe 951879955 951336960 1 2257 48 :=
  scan_sound 951879955 951336960 1 2257 [(37,0),(3,0),(7,0),(31,0),(3,0),(11968088005,0),(273861400499,0),(3,0),(210859924327,0),(5,0),(3,0),(43,0),(24806956271,0),(3,0),(5,0),(65,0),(3,0),(29,0),(155,0),(3,0),(199806233215,0),(11,0),(3,0),(7,0),(5,0),(3,0),(401600614939,0),(286924339073,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(23626879987,0),(5,0),(3,0),(65,0),(49313106491,0),(3,0),(5,0),(244894279445,0),(3,0),(52812069673,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_2353 : safe 951879955 951336960 1 2353 48 :=
  scan_sound 951879955 951336960 1 2353 [(13,0),(3,0),(177025322827,0),(7,0),(3,0),(17,0),(5,0),(3,0),(23,0),(232901211245,0),(3,0),(5,0),(299069403215,0),(3,0),(351623850019,0),(213811165769,0),(3,0),(7,0),(78908443499,0),(3,0),(95,0),(5,0),(3,0),(151089718489,0),(7,0),(3,0),(5,0),(29,0),(3,0),(71490783061,0),(19,0),(3,0),(2015,0),(41,0),(3,0),(374670614641,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(115,0),(3,0),(250402450063,0),(7,0),(3,0),(176640413833,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_2449 : safe 951879955 951336960 1 2449 48 :=
  scan_sound 951879955 951336960 1 2449 [(31,0),(3,0),(11,0),(5,0),(3,0),(70415609989,0),(23,0),(3,0),(5,0),(362549965517,0),(3,0),(7,0),(53627976623,0),(3,0),(97011597955,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(381004979777,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(196391243533,0),(17,0),(3,0),(43,0),(301017065429,0),(3,0),(72825761257,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_2545 : safe 951879955 951336960 1 2545 48 :=
  scan_sound 951879955 951336960 1 2545 [(5,0),(3,0),(480895459339,0),(237919827185,0),(3,0),(5,0),(62799215315,0),(3,0),(13,0),(11,0),(3,0),(17,0),(7,0),(3,0),(31,0),(5,0),(3,0),(226968231229,0),(29,0),(3,0),(5,0),(13,0),(3,0),(216586821529,0),(202122195623,0),(3,0),(7,0),(23,0),(3,0),(19,0),(5,0),(3,0),(36647841079,0),(7,0),(3,0),(5,0),(440761030079,0),(3,0),(2185,0),(43,0),(3,0),(37,0),(11,0),(3,0),(104711199055,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_2641 : safe 951879955 951336960 1 2641 48 :=
  scan_sound 951879955 951336960 1 2641 [(19,0),(3,0),(5,0),(158069110865,0),(3,0),(11,0),(7,0),(3,0),(320394784999,0),(95,0),(3,0),(464231395297,0),(5,0),(3,0),(17,0),(86395607657,0),(3,0),(5,0),(65,0),(3,0),(7,0),(435630313829,0),(3,0),(386128341241,0),(44205540359,0),(3,0),(7208788891,0),(5,0),(3,0),(347072361589,0),(37,0),(3,0),(5,0),(144283657661,0),(3,0),(56496677521,0),(115,0),(3,0),(11,0),(438956145689,0),(3,0),(7,0),(5,0),(3,0),(65,0),(438154905749,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_2737 : safe 951879955 951336960 1 2737 48 :=
  scan_sound 951879955 951336960 1 2737 [(7,0),(3,0),(453283254475,0),(13,0),(3,0),(41,0),(101935669139,0),(3,0),(292505014855,0),(5,0),(3,0),(31,0),(11,0),(3,0),(5,0),(48382894025,0),(3,0),(17,0),(47,0),(3,0),(44167077727,0),(7,0),(3,0),(11,0),(5,0),(3,0),(155,0),(116527461473,0),(3,0),(5,0),(339778209731,0),(3,0),(277138518007,0),(271872995357,0),(3,0),(7,0),(53,0),(3,0),(29,0),(5,0),(3,0),(235,0),(7,0),(3,0),(5,0),(11,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_2833 : safe 951879955 951336960 1 2833 48 :=
  scan_sound 951879955 951336960 1 2833 [(65,0),(3,0),(380673846571,0),(17,0),(3,0),(419848692229,0),(5,0),(3,0),(7,0),(3565,0),(3,0),(5,0),(449696848175,0),(3,0),(216469593091,0),(7,0),(3,0),(47,0),(19,0),(3,0),(13,0),(5,0),(3,0),(534608778169,0),(43,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(115,0),(13,0),(3,0),(361602785617,0),(5,0),(3,0),(519196185139,0),(41,0),(3,0),(5,0),(180660454523,0),(3,0),(23,0),(37,0),(3,0),(386309337961,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_2929 : safe 951879955 951336960 1 2929 48 :=
  scan_sound 951879955 951336960 1 2929 [(29,0),(3,0),(7,0),(5,0),(3,0),(521045570149,0),(17,0),(3,0),(5,0),(7,0),(3,0),(13,0),(366678801551,0),(3,0),(29468700259,0),(11,0),(3,0),(1235,0),(5,0),(3,0),(499992811039,0),(452761432709,0),(3,0),(5,0),(13,0),(3,0),(11,0),(19,0),(3,0),(29,0),(7,0),(3,0),(41,0),(5,0),(3,0),(338409843889,0),(95,0),(3,0),(5,0),(31,0),(3,0),(312927080173,0),(23,0),(3,0),(7,0),(385560610229,0),(3,0),(451064854729,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_3025 : safe 951879955 951336960 1 3025 48 :=
  scan_sound 951879955 951336960 1 3025 [(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(155,0),(3,0),(65,0),(17,0),(3,0),(11,0),(96670406639,0),(3,0),(43,0),(5,0),(3,0),(7,0),(4398309899,0),(3,0),(5,0),(65,0),(3,0),(37,0),(7,0),(3,0),(17,0),(116263047809,0),(3,0),(206927082997,0),(5,0),(3,0),(121008306199,0),(11,0),(3,0),(5,0),(19,0),(3,0),(7,0),(29,0),(3,0),(13,0),(391035628859,0),(3,0),(11,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_3121 : safe 951879955 951336960 1 3121 48 :=
  scan_sound 951879955 951336960 1 3121 [(273020935991,0),(3,0),(5,0),(53,0),(3,0),(31,0),(13,0),(3,0),(469877819335,0),(43,0),(3,0),(7,0),(5,0),(3,0),(47,0),(23,0),(3,0),(5,0),(7,0),(3,0),(29,0),(363088984901,0),(3,0),(191140777945,0),(384111108839,0),(3,0),(19,0),(5,0),(3,0),(11,0),(433317716291,0),(3,0),(5,0),(48870451613,0),(3,0),(95,0),(31,0),(3,0),(23,0),(7,0),(3,0),(219622241197,0),(5,0),(3,0),(403714647439,0),(13,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_3217 : safe 951879955 951336960 1 3217 48 :=
  scan_sound 951879955 951336960 1 3217 [(307546006679,0),(3,0),(230116478635,0),(11,0),(3,0),(7,0),(95,0),(3,0),(53,0),(5,0),(3,0),(41,0),(7,0),(3,0),(5,0),(17,0),(3,0),(537563352541,0),(278426030795,0),(3,0),(514474937407,0),(598712662949,0),(3,0),(13,0),(5,0),(3,0),(7,0),(235881396545,0),(3,0),(5,0),(29,0),(3,0),(17,0),(7,0),(3,0),(19,0),(11,0),(3,0),(37,0),(5,0),(3,0),(231523262989,0),(65,0),(3,0),(5,0),(567893306069,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_3313 : safe 951879955 951336960 1 3313 48 :=
  scan_sound 951879955 951336960 1 3313 [(375525433847,0),(3,0),(31,0),(441394294769,0),(3,0),(490718184421,0),(5,0),(3,0),(34482778759,0),(394938985517,0),(3,0),(5,0),(47,0),(3,0),(13,0),(95,0),(3,0),(155,0),(17,0),(3,0),(7,0),(5,0),(3,0),(430534806169,0),(270376672679,0),(3,0),(5,0),(7,0),(3,0),(256948775701,0),(158984764931,0),(3,0),(11,0),(31,0),(3,0),(17,0),(5,0),(3,0),(59277949459,0),(280052139449,0),(3,0),(5,0),(43,0),(3,0),(19,0),(41,0),(3,0),(188103777865,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_3409 : safe 951879955 951336960 1 3409 48 :=
  scan_sound 951879955 951336960 1 3409 [(7,0),(3,0),(73402601323,0),(5,0),(3,0),(13,0),(11,0),(3,0),(5,0),(23,0),(3,0),(47,0),(174217065839,0),(3,0),(7,0),(19,0),(3,0),(11,0),(5,0),(3,0),(115,0),(7,0),(3,0),(5,0),(1235,0),(3,0),(142134937243,0),(145041965057,0),(3,0),(471282808693,0),(130401751139,0),(3,0),(23,0),(5,0),(3,0),(7,0),(59,0),(3,0),(5,0),(11,0),(3,0),(513176581837,0),(7,0),(3,0),(13,0),(250682346389,0),(3,0),(31,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_3505 : safe 951879955 951336960 1 3505 1 :=
  scan_sound 951879955 951336960 1 3505 [(5,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 951879955 951336960 1 := block (n:=1729) (join (join (join (join (join z_1_1_2_1_11_49 z_1_1_2_1_11_145) (join z_1_1_2_1_11_241 z_1_1_2_1_11_337)) (join (join z_1_1_2_1_11_433 z_1_1_2_1_11_529) (join z_1_1_2_1_11_625 (join z_1_1_2_1_11_721 z_1_1_2_1_11_817)))) (join (join (join z_1_1_2_1_11_913 z_1_1_2_1_11_1009) (join z_1_1_2_1_11_1105 z_1_1_2_1_11_1201)) (join (join z_1_1_2_1_11_1297 z_1_1_2_1_11_1393) (join z_1_1_2_1_11_1489 (join z_1_1_2_1_11_1585 z_1_1_2_1_11_1681))))) (join (join (join (join z_1_1_2_1_11_1777 z_1_1_2_1_11_1873) (join z_1_1_2_1_11_1969 z_1_1_2_1_11_2065)) (join (join z_1_1_2_1_11_2161 z_1_1_2_1_11_2257) (join z_1_1_2_1_11_2353 (join z_1_1_2_1_11_2449 z_1_1_2_1_11_2545)))) (join (join (join z_1_1_2_1_11_2641 z_1_1_2_1_11_2737) (join z_1_1_2_1_11_2833 (join z_1_1_2_1_11_2929 z_1_1_2_1_11_3025))) (join (join z_1_1_2_1_11_3121 z_1_1_2_1_11_3217) (join z_1_1_2_1_11_3313 (join z_1_1_2_1_11_3409 z_1_1_2_1_11_3505)))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_49 : safe 951879955 951336960 2 49 48 :=
  scan_sound 951879955 951336960 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_145 : safe 951879955 951336960 2 145 48 :=
  scan_sound 951879955 951336960 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_241 : safe 951879955 951336960 2 241 48 :=
  scan_sound 951879955 951336960 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_337 : safe 951879955 951336960 2 337 48 :=
  scan_sound 951879955 951336960 2 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_433 : safe 951879955 951336960 2 433 48 :=
  scan_sound 951879955 951336960 2 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_529 : safe 951879955 951336960 2 529 48 :=
  scan_sound 951879955 951336960 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_625 : safe 951879955 951336960 2 625 48 :=
  scan_sound 951879955 951336960 2 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_721 : safe 951879955 951336960 2 721 48 :=
  scan_sound 951879955 951336960 2 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_817 : safe 951879955 951336960 2 817 48 :=
  scan_sound 951879955 951336960 2 817 [(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_913 : safe 951879955 951336960 2 913 48 :=
  scan_sound 951879955 951336960 2 913 [(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1009 : safe 951879955 951336960 2 1009 48 :=
  scan_sound 951879955 951336960 2 1009 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1105 : safe 951879955 951336960 2 1105 48 :=
  scan_sound 951879955 951336960 2 1105 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1201 : safe 951879955 951336960 2 1201 48 :=
  scan_sound 951879955 951336960 2 1201 [(0,0),(3,0),(5,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1297 : safe 951879955 951336960 2 1297 48 :=
  scan_sound 951879955 951336960 2 1297 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(19,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1393 : safe 951879955 951336960 2 1393 48 :=
  scan_sound 951879955 951336960 2 1393 [(7,0),(3,0),(11,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(31,0),(0,0),(3,0),(7,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1489 : safe 951879955 951336960 2 1489 48 :=
  scan_sound 951879955 951336960 2 1489 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17,0),(3,0),(37,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(29,0),(3,0),(23,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1585 : safe 951879955 951336960 2 1585 48 :=
  scan_sound 951879955 951336960 2 1585 [(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(23,0),(3,0),(0,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1681 : safe 951879955 951336960 2 1681 48 :=
  scan_sound 951879955 951336960 2 1681 [(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(5,0),(3,0),(37,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(95,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1777 : safe 951879955 951336960 2 1777 48 :=
  scan_sound 951879955 951336960 2 1777 [(65,0),(3,0),(13,0),(368225112360023,0),(3,0),(195074721904799,0),(580044677409551,0),(3,0),(11,0),(5,0),(3,0),(7,0),(241846480658519,0),(3,0),(5,0),(13,0),(3,0),(363947979924335,0),(7,0),(3,0),(23,0),(17,0),(3,0),(2015,0),(5,0),(3,0),(31,0),(95,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(441204583859159,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(534288497871647,0),(3,0),(5,0),(168930982250879,0),(3,0),(272241256485095,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1873 : safe 951879955 951336960 2 1873 48 :=
  scan_sound 951879955 951336960 2 1873 [(95,0),(3,0),(35871017815487,0),(176408935645079,0),(3,0),(7,0),(5,0),(3,0),(67960501271111,0),(31,0),(3,0),(5,0),(7,0),(3,0),(65,0),(11,0),(3,0),(1235,0),(23,0),(3,0),(125312496054839,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(128903233653503,0),(65,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(95,0),(309622725626951,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_1969 : safe 951879955 951336960 2 1969 48 :=
  scan_sound 951879955 951336960 2 1969 [(11,0),(3,0),(334124369899391,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(95,0),(3,0),(11,0),(129364555981271,0),(3,0),(612855987683375,0),(674920942872551,0),(3,0),(588059770921967,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(487614223160135,0),(3,0),(43,0),(7,0),(3,0),(329439736944959,0),(452381534624111,0),(3,0),(19,0),(5,0),(3,0),(277005503595095,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(710229347909279,0),(3,0),(11,0),(29,0),(3,0),(1235,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_2065 : safe 951879955 951336960 2 2065 48 :=
  scan_sound 951879955 951336960 2 2065 [(5,0),(3,0),(742755616110911,0),(19,0),(3,0),(5,0),(31,0),(3,0),(74360206561223,0),(65,0),(3,0),(32488191353591,0),(65,0),(3,0),(7,0),(5,0),(3,0),(471499647737903,0),(11,0),(3,0),(5,0),(7,0),(3,0),(578986503868679,0),(155,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(422876670883367,0),(600138014387951,0),(3,0),(5,0),(102094888285175,0),(3,0),(65,0),(5810065446599,0),(3,0),(19,0),(7,0),(3,0),(114579710955287,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_2161 : safe 951879955 951336960 2 2161 48 :=
  scan_sound 951879955 951336960 2 2161 [(65,0),(3,0),(5,0),(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(96370300669967,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(204723356711519,0),(3,0),(349190731897415,0),(47,0),(3,0),(65,0),(5,0),(3,0),(7,0),(419399037450479,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(155,0),(65,0),(3,0),(163998936538511,0),(5,0),(3,0),(13,0),(665464686424703,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_2257 : safe 951879955 951336960 2 2257 48 :=
  scan_sound 951879955 951336960 2 2257 [(37,0),(3,0),(7,0),(31,0),(3,0),(670545420256223,0),(489525984661967,0),(3,0),(286035160171847,0),(5,0),(3,0),(43,0),(440150709178391,0),(3,0),(5,0),(95,0),(3,0),(29,0),(137732234299391,0),(3,0),(65,0),(11,0),(3,0),(7,0),(5,0),(3,0),(157051301992607,0),(591364871651639,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(447529112998991,0),(5,0),(3,0),(896130398657999,0),(871070624651231,0),(3,0),(5,0),(26391980224703,0),(3,0),(104894781569831,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_2353 : safe 951879955 951336960 2 2353 48 :=
  scan_sound 951879955 951336960 2 2353 [(13,0),(3,0),(382900346308223,0),(7,0),(3,0),(17,0),(5,0),(3,0),(23,0),(449438328969359,0),(3,0),(5,0),(749350262818007,0),(3,0),(155,0),(799820095401191,0),(3,0),(7,0),(371808379584959,0),(3,0),(59115698820599,0),(5,0),(3,0),(782655152530631,0),(7,0),(3,0),(5,0),(29,0),(3,0),(430233707766335,0),(19,0),(3,0),(653009300692583,0),(41,0),(3,0),(155,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(202821678613919,0),(3,0),(36607183701335,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_2449 : safe 951879955 951336960 2 2449 48 :=
  scan_sound 951879955 951336960 2 2449 [(31,0),(3,0),(11,0),(5,0),(3,0),(165551624282207,0),(23,0),(3,0),(5,0),(973249247688911,0),(3,0),(7,0),(65,0),(3,0),(95,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(694795492693943,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(378047654971127,0),(3,0),(5,0),(7,0),(3,0),(65,0),(17,0),(3,0),(43,0),(888065360536895,0),(3,0),(912930252225959,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_2545 : safe 951879955 951336960 2 2545 48 :=
  scan_sound 951879955 951336960 2 2545 [(5,0),(3,0),(608801426735615,0),(65,0),(3,0),(5,0),(1235,0),(3,0),(13,0),(11,0),(3,0),(17,0),(7,0),(3,0),(31,0),(5,0),(3,0),(516237536257391,0),(29,0),(3,0),(5,0),(13,0),(3,0),(95,0),(553240715359175,0),(3,0),(7,0),(23,0),(3,0),(19,0),(5,0),(3,0),(2015,0),(7,0),(3,0),(5,0),(661833318825911,0),(3,0),(299828856232847,0),(43,0),(3,0),(37,0),(11,0),(3,0),(95,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_2641 : safe 951879955 951336960 2 2641 48 :=
  scan_sound 951879955 951336960 2 2641 [(19,0),(3,0),(5,0),(666323354941847,0),(3,0),(11,0),(7,0),(3,0),(670894046023751,0),(486674865647951,0),(3,0),(45154001032823,0),(5,0),(3,0),(17,0),(2945,0),(3,0),(5,0),(762704659799807,0),(3,0),(7,0),(23789039304095,0),(3,0),(65,0),(387081537632903,0),(3,0),(1196394222575519,0),(5,0),(3,0),(556424951438591,0),(37,0),(3,0),(5,0),(65,0),(3,0),(1188523859093783,0),(65,0),(3,0),(11,0),(322513324881479,0),(3,0),(7,0),(5,0),(3,0),(1381514984661911,0),(1245947799321023,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_2737 : safe 951879955 951336960 2 2737 48 :=
  scan_sound 951879955 951336960 2 2737 [(7,0),(3,0),(207677880671615,0),(13,0),(3,0),(41,0),(634887855956111,0),(3,0),(155,0),(5,0),(3,0),(31,0),(11,0),(3,0),(5,0),(261210791539175,0),(3,0),(17,0),(47,0),(3,0),(1364893598623991,0),(7,0),(3,0),(11,0),(5,0),(3,0),(36208900896095,0),(65,0),(3,0),(5,0),(594925257824111,0),(3,0),(407314149562727,0),(1296875365498031,0),(3,0),(7,0),(53,0),(3,0),(29,0),(5,0),(3,0),(95,0),(7,0),(3,0),(5,0),(11,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_2833 : safe 951879955 951336960 2 2833 48 :=
  scan_sound 951879955 951336960 2 2833 [(624993903622055,0),(3,0),(65,0),(17,0),(3,0),(65,0),(5,0),(3,0),(7,0),(365793447381455,0),(3,0),(5,0),(2945,0),(3,0),(95,0),(7,0),(3,0),(47,0),(19,0),(3,0),(13,0),(5,0),(3,0),(1177900451756807,0),(43,0),(3,0),(5,0),(1117326082172087,0),(3,0),(7,0),(11,0),(3,0),(1175350252448807,0),(13,0),(3,0),(1069865530554263,0),(5,0),(3,0),(887896144153295,0),(41,0),(3,0),(5,0),(1616512402408031,0),(3,0),(23,0),(37,0),(3,0),(5104369132199,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_2929 : safe 951879955 951336960 2 2929 48 :=
  scan_sound 951879955 951336960 2 2929 [(29,0),(3,0),(7,0),(5,0),(3,0),(155,0),(17,0),(3,0),(5,0),(7,0),(3,0),(13,0),(58683935131991,0),(3,0),(819897016200623,0),(11,0),(3,0),(612578895382127,0),(5,0),(3,0),(337135508341367,0),(95,0),(3,0),(5,0),(13,0),(3,0),(11,0),(19,0),(3,0),(29,0),(7,0),(3,0),(41,0),(5,0),(3,0),(65,0),(155,0),(3,0),(5,0),(31,0),(3,0),(991401632579471,0),(23,0),(3,0),(7,0),(65,0),(3,0),(1718059442626535,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_3025 : safe 951879955 951336960 2 3025 48 :=
  scan_sound 951879955 951336960 2 3025 [(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1144913438158799,0),(3,0),(80913763130183,0),(17,0),(3,0),(11,0),(983697321776663,0),(3,0),(43,0),(5,0),(3,0),(7,0),(569186878699007,0),(3,0),(5,0),(96640148715167,0),(3,0),(37,0),(7,0),(3,0),(17,0),(931725389388599,0),(3,0),(430796243830271,0),(5,0),(3,0),(95,0),(11,0),(3,0),(5,0),(19,0),(3,0),(7,0),(29,0),(3,0),(13,0),(794074301654495,0),(3,0),(11,0),(5,0),(3,0),(185163561567527,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_3121 : safe 951879955 951336960 2 3121 48 :=
  scan_sound 951879955 951336960 2 3121 [(550763323822055,0),(3,0),(5,0),(53,0),(3,0),(31,0),(13,0),(3,0),(1624277213770247,0),(43,0),(3,0),(7,0),(5,0),(3,0),(47,0),(23,0),(3,0),(5,0),(7,0),(3,0),(29,0),(1582419103148255,0),(3,0),(155,0),(989802303648839,0),(3,0),(19,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(155,0),(3,0),(1484597230410071,0),(31,0),(3,0),(23,0),(7,0),(3,0),(95,0),(5,0),(3,0),(913884401273687,0),(13,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_3217 : safe 951879955 951336960 2 3217 48 :=
  scan_sound 951879955 951336960 2 3217 [(405525526958759,0),(3,0),(1870812526550591,0),(11,0),(3,0),(7,0),(155,0),(3,0),(53,0),(5,0),(3,0),(41,0),(7,0),(3,0),(5,0),(17,0),(3,0),(631917099639599,0),(65,0),(3,0),(1525163161687223,0),(65,0),(3,0),(13,0),(5,0),(3,0),(7,0),(583855312777655,0),(3,0),(5,0),(29,0),(3,0),(17,0),(7,0),(3,0),(19,0),(11,0),(3,0),(37,0),(5,0),(3,0),(1681879220697167,0),(715931828037983,0),(3,0),(5,0),(1255978234459967,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_3313 : safe 951879955 951336960 2 3313 48 :=
  scan_sound 951879955 951336960 2 3313 [(95,0),(3,0),(31,0),(1100976699324503,0),(3,0),(1902355019832479,0),(5,0),(3,0),(1132624276936583,0),(65,0),(3,0),(5,0),(47,0),(3,0),(13,0),(1466376150903143,0),(3,0),(604566632638319,0),(17,0),(3,0),(7,0),(5,0),(3,0),(846831345760583,0),(1070586829818311,0),(3,0),(5,0),(7,0),(3,0),(1924425965193407,0),(155,0),(3,0),(11,0),(31,0),(3,0),(17,0),(5,0),(3,0),(1235,0),(208285815854855,0),(3,0),(5,0),(43,0),(3,0),(19,0),(41,0),(3,0),(1087094088049895,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_3409 : safe 951879955 951336960 2 3409 48 :=
  scan_sound 951879955 951336960 2 3409 [(7,0),(3,0),(1732512800663999,0),(5,0),(3,0),(13,0),(11,0),(3,0),(5,0),(23,0),(3,0),(47,0),(1644423443732759,0),(3,0),(7,0),(19,0),(3,0),(11,0),(5,0),(3,0),(1558438032752183,0),(7,0),(3,0),(5,0),(557521222160519,0),(3,0),(65,0),(636694984566839,0),(3,0),(65,0),(95,0),(3,0),(23,0),(5,0),(3,0),(7,0),(59,0),(3,0),(5,0),(11,0),(3,0),(104592082473167,0),(7,0),(3,0),(13,0),(837236335184831,0),(3,0),(31,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_3505 : safe 951879955 951336960 2 3505 1 :=
  scan_sound 951879955 951336960 2 3505 [(5,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 951879955 951336960 2 := block (n:=1729) (join (join (join (join (join z_1_1_2_1_12_49 z_1_1_2_1_12_145) (join z_1_1_2_1_12_241 z_1_1_2_1_12_337)) (join (join z_1_1_2_1_12_433 z_1_1_2_1_12_529) (join z_1_1_2_1_12_625 (join z_1_1_2_1_12_721 z_1_1_2_1_12_817)))) (join (join (join z_1_1_2_1_12_913 z_1_1_2_1_12_1009) (join z_1_1_2_1_12_1105 z_1_1_2_1_12_1201)) (join (join z_1_1_2_1_12_1297 z_1_1_2_1_12_1393) (join z_1_1_2_1_12_1489 (join z_1_1_2_1_12_1585 z_1_1_2_1_12_1681))))) (join (join (join (join z_1_1_2_1_12_1777 z_1_1_2_1_12_1873) (join z_1_1_2_1_12_1969 z_1_1_2_1_12_2065)) (join (join z_1_1_2_1_12_2161 z_1_1_2_1_12_2257) (join z_1_1_2_1_12_2353 (join z_1_1_2_1_12_2449 z_1_1_2_1_12_2545)))) (join (join (join z_1_1_2_1_12_2641 z_1_1_2_1_12_2737) (join z_1_1_2_1_12_2833 (join z_1_1_2_1_12_2929 z_1_1_2_1_12_3025))) (join (join z_1_1_2_1_12_3121 z_1_1_2_1_12_3217) (join z_1_1_2_1_12_3313 (join z_1_1_2_1_12_3409 z_1_1_2_1_12_3505)))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_49 : safe 951879955 951336960 3 49 48 :=
  scan_sound 951879955 951336960 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_145 : safe 951879955 951336960 3 145 48 :=
  scan_sound 951879955 951336960 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_241 : safe 951879955 951336960 3 241 48 :=
  scan_sound 951879955 951336960 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_337 : safe 951879955 951336960 3 337 48 :=
  scan_sound 951879955 951336960 3 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_433 : safe 951879955 951336960 3 433 48 :=
  scan_sound 951879955 951336960 3 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_529 : safe 951879955 951336960 3 529 48 :=
  scan_sound 951879955 951336960 3 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_625 : safe 951879955 951336960 3 625 48 :=
  scan_sound 951879955 951336960 3 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_721 : safe 951879955 951336960 3 721 25 :=
  scan_sound 951879955 951336960 3 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 951879955 951336960 3 := block (n:=361) (join (join (join z_1_1_2_1_13_49 z_1_1_2_1_13_145) (join z_1_1_2_1_13_241 z_1_1_2_1_13_337)) (join (join z_1_1_2_1_13_433 z_1_1_2_1_13_529) (join z_1_1_2_1_13_625 z_1_1_2_1_13_721))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_49 : safe 951879955 951336960 4 49 48 :=
  scan_sound 951879955 951336960 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_145 : safe 951879955 951336960 4 145 30 :=
  scan_sound 951879955 951336960 4 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 951879955 951336960 4 := block (n:=78) (join z_1_1_2_1_14_49 z_1_1_2_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_49 : safe 951879955 951336960 5 49 18 :=
  scan_sound 951879955 951336960 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 951879955 951336960 5 := block (n:=18) z_1_1_2_1_15_49 (by decide)
private lemma b_1_1_2_1_16 : barrier 951879955 951336960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 951879955 951336960 [] := by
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

private lemma row_1_1_2_1 : certified 20252765 19819520 [47] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 416738857 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 658256835537095 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 627835715 615024480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_6 : certified 579819467352515 568007089172320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 47] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_49 : safe 21893238965 21882470400 1 49 48 :=
  scan_sound 21893238965 21882470400 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_145 : safe 21893238965 21882470400 1 145 48 :=
  scan_sound 21893238965 21882470400 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_241 : safe 21893238965 21882470400 1 241 48 :=
  scan_sound 21893238965 21882470400 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_337 : safe 21893238965 21882470400 1 337 48 :=
  scan_sound 21893238965 21882470400 1 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_433 : safe 21893238965 21882470400 1 433 48 :=
  scan_sound 21893238965 21882470400 1 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_529 : safe 21893238965 21882470400 1 529 48 :=
  scan_sound 21893238965 21882470400 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_625 : safe 21893238965 21882470400 1 625 48 :=
  scan_sound 21893238965 21882470400 1 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_721 : safe 21893238965 21882470400 1 721 48 :=
  scan_sound 21893238965 21882470400 1 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_817 : safe 21893238965 21882470400 1 817 48 :=
  scan_sound 21893238965 21882470400 1 817 [(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_913 : safe 21893238965 21882470400 1 913 48 :=
  scan_sound 21893238965 21882470400 1 913 [(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1009 : safe 21893238965 21882470400 1 1009 48 :=
  scan_sound 21893238965 21882470400 1 1009 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1105 : safe 21893238965 21882470400 1 1105 48 :=
  scan_sound 21893238965 21882470400 1 1105 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1201 : safe 21893238965 21882470400 1 1201 48 :=
  scan_sound 21893238965 21882470400 1 1201 [(0,0),(3,0),(5,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1297 : safe 21893238965 21882470400 1 1297 48 :=
  scan_sound 21893238965 21882470400 1 1297 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(19,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1393 : safe 21893238965 21882470400 1 1393 48 :=
  scan_sound 21893238965 21882470400 1 1393 [(7,0),(3,0),(11,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(31,0),(0,0),(3,0),(7,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1489 : safe 21893238965 21882470400 1 1489 48 :=
  scan_sound 21893238965 21882470400 1 1489 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17,0),(3,0),(37,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(29,0),(3,0),(23,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1585 : safe 21893238965 21882470400 1 1585 48 :=
  scan_sound 21893238965 21882470400 1 1585 [(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(23,0),(3,0),(0,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1681 : safe 21893238965 21882470400 1 1681 48 :=
  scan_sound 21893238965 21882470400 1 1681 [(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(5,0),(3,0),(37,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(0,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1777 : safe 21893238965 21882470400 1 1777 48 :=
  scan_sound 21893238965 21882470400 1 1777 [(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(7,0),(3,0),(23,0),(17,0),(3,0),(0,0),(5,0),(3,0),(31,0),(0,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(0,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1873 : safe 21893238965 21882470400 1 1873 48 :=
  scan_sound 21893238965 21882470400 1 1873 [(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(31,0),(3,0),(5,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(0,0),(0,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_1969 : safe 21893238965 21882470400 1 1969 48 :=
  scan_sound 21893238965 21882470400 1 1969 [(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(43,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(5,0),(3,0),(7371762078263,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(65,0),(3,0),(11,0),(29,0),(3,0),(6748400026079,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_2065 : safe 21893238965 21882470400 1 2065 48 :=
  scan_sound 21893238965 21882470400 1 2065 [(5,0),(3,0),(115,0),(19,0),(3,0),(5,0),(31,0),(3,0),(1671865912817,0),(2537462021179,0),(3,0),(2808273743111,0),(95,0),(3,0),(7,0),(5,0),(3,0),(2313077161643,0),(11,0),(3,0),(5,0),(7,0),(3,0),(5205854179247,0),(8914024667089,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(2589263568833,0),(65,0),(3,0),(5,0),(5531211625081,0),(3,0),(3713305964357,0),(6684982344079,0),(3,0),(19,0),(7,0),(3,0),(9135764666729,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_2161 : safe 21893238965 21882470400 1 2161 48 :=
  scan_sound 21893238965 21882470400 1 2161 [(5405,0),(3,0),(5,0),(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(5579717592283,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(95,0),(3,0),(115,0),(47,0),(3,0),(2051769800189,0),(5,0),(3,0),(7,0),(507652583797,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(5097407479781,0),(8514459420463,0),(3,0),(6545271243419,0),(5,0),(3,0),(13,0),(3920143918867,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_2257 : safe 21893238965 21882470400 1 2257 48 :=
  scan_sound 21893238965 21882470400 1 2257 [(37,0),(3,0),(7,0),(31,0),(3,0),(7790965417091,0),(869472774853,0),(3,0),(9660941205809,0),(5,0),(3,0),(43,0),(4842918754537,0),(3,0),(5,0),(65,0),(3,0),(29,0),(155,0),(3,0),(5360211591641,0),(11,0),(3,0),(7,0),(5,0),(3,0),(6370441993373,0),(1442065447,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(7286394566789,0),(5,0),(3,0),(65,0),(1535787637117,0),(3,0),(5,0),(2023945732531,0),(3,0),(621222913727,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_2353 : safe 21893238965 21882470400 1 2353 48 :=
  scan_sound 21893238965 21882470400 1 2353 [(13,0),(3,0),(2614554105581,0),(7,0),(3,0),(17,0),(5,0),(3,0),(23,0),(2451282419227,0),(3,0),(5,0),(1054017895561,0),(3,0),(5780147450837,0),(1038636774559,0),(3,0),(7,0),(8157736382413,0),(3,0),(95,0),(5,0),(3,0),(1199603558543,0),(7,0),(3,0),(5,0),(29,0),(3,0),(298257763187,0),(19,0),(3,0),(2015,0),(41,0),(3,0),(5047951732919,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(115,0),(3,0),(8533882829897,0),(7,0),(3,0),(1067473729631,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_2449 : safe 21893238965 21882470400 1 2449 48 :=
  scan_sound 21893238965 21882470400 1 2449 [(31,0),(3,0),(11,0),(5,0),(3,0),(7113572841923,0),(23,0),(3,0),(5,0),(20857941691,0),(3,0),(7,0),(6517970290729,0),(3,0),(3153205643381,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(6626983293799,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(10286489345147,0),(17,0),(3,0),(43,0),(4256057720563,0),(3,0),(5466933772799,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_2545 : safe 21893238965 21882470400 1 2545 48 :=
  scan_sound 21893238965 21882470400 1 2545 [(5,0),(3,0),(3583384552493,0),(8986586714167,0),(3,0),(5,0),(3132651467941,0),(3,0),(13,0),(11,0),(3,0),(17,0),(7,0),(3,0),(31,0),(5,0),(3,0),(3577744846283,0),(29,0),(3,0),(5,0),(13,0),(3,0),(8310226615247,0),(4898496031729,0),(3,0),(7,0),(23,0),(3,0),(19,0),(5,0),(3,0),(3651796783073,0),(7,0),(3,0),(5,0),(7426814261401,0),(3,0),(2185,0),(43,0),(3,0),(37,0),(11,0),(3,0),(5391783328649,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_2641 : safe 21893238965 21882470400 1 2641 48 :=
  scan_sound 21893238965 21882470400 1 2641 [(19,0),(3,0),(5,0),(6538692928471,0),(3,0),(11,0),(7,0),(3,0),(2610656102321,0),(95,0),(3,0),(573722514119,0),(5,0),(3,0),(17,0),(2250860693887,0),(3,0),(5,0),(65,0),(3,0),(7,0),(2060526947299,0),(3,0),(3064792643951,0),(4790705856913,0),(3,0),(10066982127389,0),(5,0),(3,0),(440680815443,0),(37,0),(3,0),(5,0),(6646679501131,0),(3,0),(3639321162647,0),(115,0),(3,0),(11,0),(9793511265103,0),(3,0),(7,0),(5,0),(3,0),(65,0),(4360708381747,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_2737 : safe 21893238965 21882470400 1 2737 48 :=
  scan_sound 21893238965 21882470400 1 2737 [(7,0),(3,0),(5021985411437,0),(13,0),(3,0),(41,0),(8901078085093,0),(3,0),(4655600069969,0),(5,0),(3,0),(31,0),(11,0),(3,0),(5,0),(8913131907871,0),(3,0),(17,0),(47,0),(3,0),(7019974483961,0),(7,0),(3,0),(11,0),(5,0),(3,0),(155,0),(11164248982087,0),(3,0),(5,0),(1845183542581,0),(3,0),(7113159858977,0),(3501928291819,0),(3,0),(7,0),(53,0),(3,0),(29,0),(5,0),(3,0),(235,0),(7,0),(3,0),(5,0),(11,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_2833 : safe 21893238965 21882470400 1 2833 48 :=
  scan_sound 21893238965 21882470400 1 2833 [(65,0),(3,0),(7958770152461,0),(17,0),(3,0),(3531474322499,0),(5,0),(3,0),(7,0),(3565,0),(3,0),(5,0),(1092413179561,0),(3,0),(4690000784117,0),(7,0),(3,0),(47,0),(19,0),(3,0),(13,0),(5,0),(3,0),(750783044783,0),(43,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(115,0),(13,0),(3,0),(7016153916119,0),(5,0),(3,0),(3334499554373,0),(41,0),(3,0),(5,0),(11353032956221,0),(3,0),(23,0),(37,0),(3,0),(7718780115071,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_2929 : safe 21893238965 21882470400 1 2929 48 :=
  scan_sound 21893238965 21882470400 1 2929 [(29,0),(3,0),(7,0),(5,0),(3,0),(12345509761763,0),(17,0),(3,0),(5,0),(7,0),(3,0),(13,0),(9279933282889,0),(3,0),(12841725134741,0),(11,0),(3,0),(1235,0),(5,0),(3,0),(8330697725753,0),(1520800729027,0),(3,0),(5,0),(13,0),(3,0),(11,0),(19,0),(3,0),(29,0),(7,0),(3,0),(41,0),(5,0),(3,0),(987621748343,0),(95,0),(3,0),(5,0),(31,0),(3,0),(1056279390107,0),(23,0),(3,0),(7,0),(10739457629203,0),(3,0),(8422281968159,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3025 : safe 21893238965 21882470400 1 3025 48 :=
  scan_sound 21893238965 21882470400 1 3025 [(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(155,0),(3,0),(65,0),(17,0),(3,0),(11,0),(9512909845993,0),(3,0),(43,0),(5,0),(3,0),(7,0),(4424029983277,0),(3,0),(5,0),(65,0),(3,0),(37,0),(7,0),(3,0),(17,0),(8658336319783,0),(3,0),(9853175289299,0),(5,0),(3,0),(4253500966913,0),(11,0),(3,0),(5,0),(19,0),(3,0),(7,0),(29,0),(3,0),(13,0),(12772239093373,0),(3,0),(11,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3121 : safe 21893238965 21882470400 1 3121 48 :=
  scan_sound 21893238965 21882470400 1 3121 [(9996026736097,0),(3,0),(5,0),(53,0),(3,0),(31,0),(13,0),(3,0),(13723777881041,0),(43,0),(3,0),(7,0),(5,0),(3,0),(47,0),(23,0),(3,0),(5,0),(7,0),(3,0),(29,0),(11233337441539,0),(3,0),(5943521457551,0),(12910753490353,0),(3,0),(19,0),(5,0),(3,0),(11,0),(8564796823477,0),(3,0),(5,0),(5133120118891,0),(3,0),(95,0),(31,0),(3,0),(23,0),(7,0),(3,0),(4521402736859,0),(5,0),(3,0),(13135291398473,0),(13,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3217 : safe 21893238965 21882470400 1 3217 48 :=
  scan_sound 21893238965 21882470400 1 3217 [(10418721640321,0),(3,0),(6458147442317,0),(11,0),(3,0),(7,0),(95,0),(3,0),(53,0),(5,0),(3,0),(41,0),(7,0),(3,0),(5,0),(17,0),(3,0),(1035730077227,0),(6466119294829,0),(3,0),(7845600626201,0),(8862769109923,0),(3,0),(13,0),(5,0),(3,0),(7,0),(9589006209127,0),(3,0),(5,0),(29,0),(3,0),(17,0),(7,0),(3,0),(19,0),(11,0),(3,0),(37,0),(5,0),(3,0),(9596540453243,0),(65,0),(3,0),(5,0),(12242730005491,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3313 : safe 21893238965 21882470400 1 3313 48 :=
  scan_sound 21893238965 21882470400 1 3313 [(199011563809,0),(3,0),(31,0),(10192298888503,0),(3,0),(7184232316259,0),(5,0),(3,0),(167381481233,0),(2505553345627,0),(3,0),(5,0),(47,0),(3,0),(13,0),(95,0),(3,0),(155,0),(17,0),(3,0),(7,0),(5,0),(3,0),(3998765091023,0),(1152354564337,0),(3,0),(5,0),(7,0),(3,0),(12347204345267,0),(8983531280629,0),(3,0),(11,0),(31,0),(3,0),(17,0),(5,0),(3,0),(6939680339813,0),(12078309898927,0),(3,0),(5,0),(43,0),(3,0),(19,0),(41,0),(3,0),(10460570366111,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3409 : safe 21893238965 21882470400 1 3409 48 :=
  scan_sound 21893238965 21882470400 1 3409 [(7,0),(3,0),(12853897087949,0),(5,0),(3,0),(13,0),(11,0),(3,0),(5,0),(23,0),(3,0),(47,0),(4749202945129,0),(3,0),(7,0),(19,0),(3,0),(11,0),(5,0),(3,0),(115,0),(7,0),(3,0),(5,0),(1235,0),(3,0),(4245947194397,0),(11073555560359,0),(3,0),(11400638926931,0),(1290983093653,0),(3,0),(23,0),(5,0),(3,0),(7,0),(59,0),(3,0),(5,0),(11,0),(3,0),(11960916298427,0),(7,0),(3,0),(13,0),(9221118529843,0),(3,0),(31,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3505 : safe 21893238965 21882470400 1 3505 48 :=
  scan_sound 21893238965 21882470400 1 3505 [(5,0),(3,0),(11,0),(6365844958327,0),(3,0),(5,0),(7224375317221,0),(3,0),(7,0),(13,0),(3,0),(11440144953191,0),(8173365581833,0),(3,0),(2945,0),(5,0),(3,0),(5098905572363,0),(115,0),(3,0),(5,0),(7860787316611,0),(3,0),(53,0),(11,0),(3,0),(1378591304381,0),(4765631274823,0),(3,0),(7,0),(5,0),(3,0),(43,0),(4465,0),(3,0),(5,0),(7,0),(3,0),(14845524365477,0),(11956715552239,0),(3,0),(17,0),(37,0),(3,0),(5897851951049,0),(5,0),(3,0),(59,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3601 : safe 21893238965 21882470400 1 3601 48 :=
  scan_sound 21893238965 21882470400 1 3601 [(13,0),(3,0),(5,0),(8142168731671,0),(3,0),(23,0),(65,0),(3,0),(13507031361521,0),(7,0),(3,0),(15004145542919,0),(5,0),(3,0),(19,0),(5854027264447,0),(3,0),(5,0),(10728934300141,0),(3,0),(11,0),(1714900289059,0),(3,0),(7,0),(41,0),(3,0),(13,0),(5,0),(3,0),(14044813573523,0),(7,0),(3,0),(5,0),(19,0),(3,0),(15473110294487,0),(5880391707769,0),(3,0),(4549384616261,0),(13,0),(3,0),(29,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3697 : safe 21893238965 21882470400 1 3697 48 :=
  scan_sound 21893238965 21882470400 1 3697 [(1784792149921,0),(3,0),(10256207426477,0),(7,0),(3,0),(11,0),(368726977573,0),(3,0),(47,0),(5,0),(3,0),(155,0),(61,0),(3,0),(5,0),(9558894216031,0),(3,0),(7,0),(560162495629,0),(3,0),(37,0),(5227504442563,0),(3,0),(19,0),(5,0),(3,0),(23,0),(11,0),(3,0),(5,0),(13,0),(3,0),(95,0),(53,0),(3,0),(394539117431,0),(65,0),(3,0),(7,0),(5,0),(3,0),(4714904521883,0),(19,0),(3,0),(5,0),(7,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3793 : safe 21893238965 21882470400 1 3793 48 :=
  scan_sound 21893238965 21882470400 1 3793 [(8781879574849,0),(3,0),(11005306381901,0),(29,0),(3,0),(5611014655619,0),(5,0),(3,0),(13,0),(37,0),(3,0),(5,0),(11,0),(3,0),(65,0),(1029864131839,0),(3,0),(43,0),(7,0),(3,0),(13195536677849,0),(5,0),(3,0),(11,0),(23,0),(3,0),(5,0),(65,0),(3,0),(8200003734227,0),(235,0),(3,0),(7,0),(17,0),(3,0),(115,0),(5,0),(3,0),(53,0),(7,0),(3,0),(5,0),(4898144043901,0),(3,0),(3330381726377,0),(11,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3889 : safe 21893238965 21882470400 1 3889 48 :=
  scan_sound 21893238965 21882470400 1 3889 [(14989440998113,0),(3,0),(17,0),(5,0),(3,0),(7,0),(47,0),(3,0),(5,0),(1058972084251,0),(3,0),(15016172477927,0),(7,0),(3,0),(9345569570261,0),(7319063187103,0),(3,0),(6297298040459,0),(5,0),(3,0),(7949267667833,0),(4235989225987,0),(3,0),(5,0),(31,0),(3,0),(7,0),(11623383870919,0),(3,0),(235,0),(11,0),(3,0),(59,0),(5,0),(3,0),(37,0),(17,0),(3,0),(5,0),(155,0),(3,0),(11,0),(29,0),(3,0),(41,0),(23,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_3985 : safe 21893238965 21882470400 1 3985 41 :=
  scan_sound 21893238965 21882470400 1 3985 [(5,0),(3,0),(95,0),(13,0),(3,0),(5,0),(7,0),(3,0),(115,0),(65,0),(3,0),(8536626918791,0),(19,0),(3,0),(8300416881269,0),(5,0),(3,0),(8885937621803,0),(8253658027117,0),(3,0),(5,0),(95,0),(3,0),(29,0),(37,0),(3,0),(11,0),(7,0),(3,0),(13,0),(5,0),(3,0),(12069427580993,0),(3650185642507,0),(3,0),(5,0),(17210016021241,0),(3,0),(31,0),(17,0),(3,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 21893238965 21882470400 1 := block (n:=2009) (join (join (join (join (join z_1_1_3_1_11_49 z_1_1_3_1_11_145) (join z_1_1_3_1_11_241 (join z_1_1_3_1_11_337 z_1_1_3_1_11_433))) (join (join z_1_1_3_1_11_529 z_1_1_3_1_11_625) (join z_1_1_3_1_11_721 (join z_1_1_3_1_11_817 z_1_1_3_1_11_913)))) (join (join (join z_1_1_3_1_11_1009 z_1_1_3_1_11_1105) (join z_1_1_3_1_11_1201 (join z_1_1_3_1_11_1297 z_1_1_3_1_11_1393))) (join (join z_1_1_3_1_11_1489 (join z_1_1_3_1_11_1585 z_1_1_3_1_11_1681)) (join z_1_1_3_1_11_1777 (join z_1_1_3_1_11_1873 z_1_1_3_1_11_1969))))) (join (join (join (join z_1_1_3_1_11_2065 z_1_1_3_1_11_2161) (join z_1_1_3_1_11_2257 (join z_1_1_3_1_11_2353 z_1_1_3_1_11_2449))) (join (join z_1_1_3_1_11_2545 z_1_1_3_1_11_2641) (join z_1_1_3_1_11_2737 (join z_1_1_3_1_11_2833 z_1_1_3_1_11_2929)))) (join (join (join z_1_1_3_1_11_3025 z_1_1_3_1_11_3121) (join z_1_1_3_1_11_3217 (join z_1_1_3_1_11_3313 z_1_1_3_1_11_3409))) (join (join z_1_1_3_1_11_3505 (join z_1_1_3_1_11_3601 z_1_1_3_1_11_3697)) (join z_1_1_3_1_11_3793 (join z_1_1_3_1_11_3889 z_1_1_3_1_11_3985)))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_49 : safe 21893238965 21882470400 2 49 48 :=
  scan_sound 21893238965 21882470400 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_145 : safe 21893238965 21882470400 2 145 48 :=
  scan_sound 21893238965 21882470400 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_241 : safe 21893238965 21882470400 2 241 48 :=
  scan_sound 21893238965 21882470400 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_337 : safe 21893238965 21882470400 2 337 48 :=
  scan_sound 21893238965 21882470400 2 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_433 : safe 21893238965 21882470400 2 433 48 :=
  scan_sound 21893238965 21882470400 2 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_529 : safe 21893238965 21882470400 2 529 48 :=
  scan_sound 21893238965 21882470400 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_625 : safe 21893238965 21882470400 2 625 48 :=
  scan_sound 21893238965 21882470400 2 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_721 : safe 21893238965 21882470400 2 721 48 :=
  scan_sound 21893238965 21882470400 2 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_817 : safe 21893238965 21882470400 2 817 48 :=
  scan_sound 21893238965 21882470400 2 817 [(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_913 : safe 21893238965 21882470400 2 913 48 :=
  scan_sound 21893238965 21882470400 2 913 [(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1009 : safe 21893238965 21882470400 2 1009 48 :=
  scan_sound 21893238965 21882470400 2 1009 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1105 : safe 21893238965 21882470400 2 1105 48 :=
  scan_sound 21893238965 21882470400 2 1105 [(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1201 : safe 21893238965 21882470400 2 1201 48 :=
  scan_sound 21893238965 21882470400 2 1201 [(0,0),(3,0),(5,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1297 : safe 21893238965 21882470400 2 1297 48 :=
  scan_sound 21893238965 21882470400 2 1297 [(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(0,0),(29,0),(3,0),(0,0),(37,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(19,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1393 : safe 21893238965 21882470400 2 1393 48 :=
  scan_sound 21893238965 21882470400 2 1393 [(7,0),(3,0),(11,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(31,0),(0,0),(3,0),(7,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1489 : safe 21893238965 21882470400 2 1489 48 :=
  scan_sound 21893238965 21882470400 2 1489 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17,0),(3,0),(37,0),(7,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(29,0),(3,0),(23,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(19,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1585 : safe 21893238965 21882470400 2 1585 48 :=
  scan_sound 21893238965 21882470400 2 1585 [(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(23,0),(3,0),(0,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1681 : safe 21893238965 21882470400 2 1681 48 :=
  scan_sound 21893238965 21882470400 2 1681 [(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(17,0),(3,0),(0,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(5,0),(3,0),(37,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(0,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1777 : safe 21893238965 21882470400 2 1777 48 :=
  scan_sound 21893238965 21882470400 2 1777 [(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(7,0),(3,0),(23,0),(17,0),(3,0),(0,0),(5,0),(3,0),(31,0),(0,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(0,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1873 : safe 21893238965 21882470400 2 1873 48 :=
  scan_sound 21893238965 21882470400 2 1873 [(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(31,0),(3,0),(5,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(0,0),(0,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_1969 : safe 21893238965 21882470400 2 1969 48 :=
  scan_sound 21893238965 21882470400 2 1969 [(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(43,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(5,0),(3,0),(6630452033075137,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(8309674206069433,0),(3,0),(11,0),(29,0),(3,0),(1235,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_2065 : safe 21893238965 21882470400 2 2065 48 :=
  scan_sound 21893238965 21882470400 2 2065 [(5,0),(3,0),(3247234613436697,0),(19,0),(3,0),(5,0),(31,0),(3,0),(18038124128062417,0),(65,0),(3,0),(7698167885946913,0),(65,0),(3,0),(7,0),(5,0),(3,0),(3783448464431017,0),(11,0),(3,0),(5,0),(7,0),(3,0),(4936663957036177,0),(155,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(9067912185427057,0),(10263925825631977,0),(3,0),(5,0),(13145508791023393,0),(3,0),(65,0),(4588451600129233,0),(3,0),(19,0),(7,0),(3,0),(5934508107647233,0),(5,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_2161 : safe 21893238965 21882470400 2 2161 48 :=
  scan_sound 21893238965 21882470400 2 2161 [(65,0),(3,0),(5,0),(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(2258284325679817,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(14171000499764473,0),(3,0),(1354528758998353,0),(47,0),(3,0),(65,0),(5,0),(3,0),(7,0),(6235859278920937,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(155,0),(65,0),(3,0),(14358575057076553,0),(5,0),(3,0),(13,0),(22184459322374617,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_2257 : safe 21893238965 21882470400 2 2257 48 :=
  scan_sound 21893238965 21882470400 2 2257 [(37,0),(3,0),(7,0),(31,0),(3,0),(1607201066364793,0),(20379088679573257,0),(3,0),(17258344974479953,0),(5,0),(3,0),(43,0),(22067514773876737,0),(3,0),(5,0),(95,0),(3,0),(29,0),(13250293863563353,0),(3,0),(65,0),(11,0),(3,0),(7,0),(5,0),(3,0),(4551336331262137,0),(16331514669145057,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(2087155881261193,0),(5,0),(3,0),(9035762156677897,0),(10020067512220537,0),(3,0),(5,0),(20792358925047193,0),(3,0),(9754562683729777,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_2353 : safe 21893238965 21882470400 2 2353 48 :=
  scan_sound 21893238965 21882470400 2 2353 [(13,0),(3,0),(22817381784274393,0),(7,0),(3,0),(17,0),(5,0),(3,0),(23,0),(11534678987226697,0),(3,0),(5,0),(24166072667625793,0),(3,0),(155,0),(24031451098606513,0),(3,0),(7,0),(20434472283188377,0),(3,0),(15845837921608993,0),(5,0),(3,0),(15788012949421777,0),(7,0),(3,0),(5,0),(29,0),(3,0),(17958297624256537,0),(19,0),(3,0),(22320643641275953,0),(41,0),(3,0),(155,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(15328501561611193,0),(3,0),(19337309585501377,0),(7,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_2449 : safe 21893238965 21882470400 2 2449 15 :=
  scan_sound 21893238965 21882470400 2 2449 [(31,0),(3,0),(11,0),(5,0),(3,0),(25364659948062457,0),(23,0),(3,0),(5,0),(3451096867047433,0),(3,0),(7,0),(65,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 21893238965 21882470400 2 := block (n:=1215) (join (join (join (join z_1_1_3_1_12_49 (join z_1_1_3_1_12_145 z_1_1_3_1_12_241)) (join z_1_1_3_1_12_337 (join z_1_1_3_1_12_433 z_1_1_3_1_12_529))) (join (join z_1_1_3_1_12_625 (join z_1_1_3_1_12_721 z_1_1_3_1_12_817)) (join (join z_1_1_3_1_12_913 z_1_1_3_1_12_1009) (join z_1_1_3_1_12_1105 z_1_1_3_1_12_1201)))) (join (join (join z_1_1_3_1_12_1297 (join z_1_1_3_1_12_1393 z_1_1_3_1_12_1489)) (join z_1_1_3_1_12_1585 (join z_1_1_3_1_12_1681 z_1_1_3_1_12_1777))) (join (join z_1_1_3_1_12_1873 (join z_1_1_3_1_12_1969 z_1_1_3_1_12_2065)) (join (join z_1_1_3_1_12_2161 z_1_1_3_1_12_2257) (join z_1_1_3_1_12_2353 z_1_1_3_1_12_2449))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_49 : safe 21893238965 21882470400 3 49 48 :=
  scan_sound 21893238965 21882470400 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_145 : safe 21893238965 21882470400 3 145 48 :=
  scan_sound 21893238965 21882470400 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_241 : safe 21893238965 21882470400 3 241 48 :=
  scan_sound 21893238965 21882470400 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_337 : safe 21893238965 21882470400 3 337 8 :=
  scan_sound 21893238965 21882470400 3 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 21893238965 21882470400 3 := block (n:=152) (join (join z_1_1_3_1_13_49 z_1_1_3_1_13_145) (join z_1_1_3_1_13_241 z_1_1_3_1_13_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_49 : safe 21893238965 21882470400 4 49 30 :=
  scan_sound 21893238965 21882470400 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 21893238965 21882470400 4 := block (n:=30) z_1_1_3_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_15_49 : safe 21893238965 21882470400 5 49 1 :=
  scan_sound 21893238965 21882470400 5 49 [(7,0)] (by decide)
private lemma b_1_1_3_1_15 : barrier 21893238965 21882470400 5 := block (n:=1) z_1_1_3_1_15_49 (by decide)
private lemma b_1_1_3_1_16 : barrier 21893238965 21882470400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 21893238965 21882470400 [] := by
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

private lemma row_1_1_3_1 : certified 465813595 455884800 [47] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 20544004031 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 4662280870189777 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_5 : certified 430188637067995 421457747558400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 47] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [47] := branch (takeCase (fun _ => quick 37694995991 (by decide)) (takeCase (fun _ => quick 2594975814297 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 319172214598835 312695516117600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 47] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 47] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [47] := branch (takeCase (fun _ => quick 17350571955623 (by decide)) (takeCase (fun _ => quick 810410037045257 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 47] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [47] := branch (takeCase (fun _ => quick 170407082950897 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 47] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [31, 47] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 47] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

private lemma row_1_2_1_1 : certified 16730545 16386048 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_6 : certified 478981299117295 469607307720768 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 47] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5 : certified 355373221925735 349049517320448 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 47] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 47] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 47] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 47] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 47] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_7_1 : certified 2476721102529505 2430317355540480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 47] := branch (takeCase row_1_2_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [31, 47] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 47] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

private lemma row_1_3_1_1 : certified 317880355 311377920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 47] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 47] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 47] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 47] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_2 : certified 2757634649130205 2709069669895680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 47] := branch (takeCase row_1_3_5_1 (takeCase row_1_3_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_6_1 : certified 2045986997741765 2007930805565440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 47] := branch (takeCase row_1_3_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [31, 47] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 47] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 47] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 47] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 47] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_2 : certified 2278046014498865 2237943054757368 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 47] := branch (takeCase row_1_4_4_1 (takeCase row_1_4_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_5_1 : certified 1690163172047545 1658737495554048 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 47] := branch (takeCase row_1_4_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [31, 47] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 47] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 47] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_3 : certified 2536425524649965 2491651507537920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 47] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase row_1_5_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_3_2 : certified 1881864098933845 1848729955161600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 47] := branch (takeCase row_1_5_3_1 (takeCase row_1_5_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_4_1 : certified 1396221750821885 1370261730001920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 47] := branch (takeCase row_1_5_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 47] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 47] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_3 : certified 2095308042102145 2054598752833536 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 47] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase row_1_6_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_2 : certified 1554583386075785 1527091669028184 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 47] := branch (takeCase row_1_6_2_1 (takeCase row_1_6_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_3_1 : certified 1153400576765905 1131951495843840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 47] := branch (takeCase row_1_6_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 47] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 47] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_2 : certified 1284221058062605 1259229298037760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 47] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2_1 : certified 952809172110965 935016853729280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 47] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 47] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 47] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 787103229135145 771008472557568 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 47] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 47] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 47] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 47] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 47] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 47] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 47] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 47] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

private lemma row_2_1_1_1 : certified 11447215 11243520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))))

private lemma row_2_1_1_2 : certified 354863665 348900480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6 : certified 327724046764465 322227736456320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 47] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_2_1_2_1 : certified 263285945 259069440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 47] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 47] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 47] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 47] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_2 : certified 2284024266177095 2249896273533360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 47] := branch (takeCase row_2_1_6_1 (takeCase row_2_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_7_1 : certified 1694598649099135 1667596835635200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 47] := branch (takeCase row_2_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [31, 47] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 47] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

private lemma row_2_2_1_1 : certified 217497085 214189056 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 47] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 47] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 47] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_3 : certified 2543081838900395 2511756523531008 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 47] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase row_2_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_5_2 : certified 1886802654668035 1863501031907424 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 47] := branch (takeCase row_2_2_5_1 (takeCase row_2_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_6_1 : certified 1399885840560155 1381205204779392 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 47] := branch (takeCase row_2_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 47] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 47] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 47] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_4 : certified 2831522123085695 2796803650687200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 47] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase row_2_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_3 : certified 2100806736482935 2075208840806400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 47] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase row_2_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_4_2 : certified 1558663062551855 1539626322716640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 47] := branch (takeCase row_2_3_4_1 (takeCase row_2_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_5_1 : certified 1156427433506215 1141153214423040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 47] := branch (takeCase row_2_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 47] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 47] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_4 : certified 2339083492983835 2306241837044640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 47] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase row_2_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_3 : certified 1735449043181555 1714180644443904 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 47] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase row_2_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_2 : certified 1287591225586315 1271870121625920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 47] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4_1 : certified 955309618983395 942698498680704 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 47] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 47] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 47] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_3 : certified 1433631818280415 1413502121041920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 47] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase row_2_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_2 : certified 1063662316788695 1050593119566480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 47] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 789168815681935 778748569804800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 47] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 47] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 47] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2 : certified 878677566042835 866311884573984 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 47] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 651922065128555 643263473876352 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 47] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 47] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 47] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 538544314671415 530430640865280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 47] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 47] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 47] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 47] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 47] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 47] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 47] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10_1 : certified 119157272720362435 113694492684660768 [31, 47] := branch (capEnd (by decide))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 47] := branch (takeCase row_2_10_1 (capEnd (by decide)))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 47] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

private lemma row_3_1_1_1 : certified 148813795 146227200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 47] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 47] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_4 : certified 2345221924661005 2311219827840000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 47] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase row_3_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_3 : certified 1740003363458165 1714780065689600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 47] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase row_3_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_2 : certified 1290970237404445 1272215038348800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 47] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6_1 : certified 957816627751685 942950930790400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 47] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 47] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 47] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_5 : certified 2611220630671705 2575265878241280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 47] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase row_3_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_4 : certified 1937357242111265 1914142449634800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 47] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase row_3_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_3 : certified 1437394082856745 1420280373657600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 47] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase row_3_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_2 : certified 1066453674377585 1053725777339760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 47] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 791239822925305 781009352847360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 47] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 47] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 47] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_4 : certified 1600425547831045 1578606750336000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 47] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase row_3_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_3 : certified 1187412503229485 1173344916889600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 47] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase row_3_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_2 : certified 880983470138005 870586391808000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 47] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 653632897199165 645270669209600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 47] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 47] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 47] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_3 : certified 980905980928705 967539189227520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 47] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 727768953592265 719128751192880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 47] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 539957610729745 533051736268800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 47] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 47] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 47] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 601200439924045 592988853542400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 47] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 446051939298485 440312636467200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 47] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 47] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 47] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 368477688985705 363078781685760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 47] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 47] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 47] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 47] := branch (capEnd (by decide))

private lemma row_3_7_3 : certified 119469975870816805 114256354232832000 [31, 47] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 47] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (takeCase row_3_7_3 (capEnd (by decide)))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_8_2 : certified 98692588762848665 94378263678563760 [31, 47] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 47] := branch (takeCase row_3_8_1 (takeCase row_3_8_2 (capEnd (by decide))))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [31, 47] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 47] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 47] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_5 : certified 1786624642038535 1757456087224320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 47] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase row_4_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_4 : certified 1325560218286655 1306281160461200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 47] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase row_4_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_3 : certified 983480161954615 969251528294400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 47] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2 : certified 729678829837295 719101199335440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 47] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 541374615685735 532989487779840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 47] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 47] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 47] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_4 : certified 1095028006410715 1079985075158880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 47] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_3 : certified 812440133788595 802730000986368 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 47] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 602778163778635 595601348840640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 47] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 447222508609955 441454271011968 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 47] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 47] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 47] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3 : certified 671146197477535 662017081589760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 47] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 497947178773655 492047787265440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 47] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 369444681025615 364728745574400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 47] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 47] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 47] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 411347669421715 405742173762528 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 47] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 47] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 47] := branch (capEnd (by decide))

private lemma row_4_4_5 : certified 119783499644788915 114560260825754016 [31, 47] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 47] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (takeCase row_4_4_5 (capEnd (by decide)))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 47] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_4 : certified 98951586663086495 94636759348190640 [31, 47] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 47] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (takeCase row_4_5_4 (capEnd (by decide))))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [31, 47] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 47] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [31, 47] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 47] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [31, 47] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 47] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 47] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_4 : certified 749229688596805 736999521350400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 47] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 555880091539565 547796113213440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 47] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 412427164690645 406448125171200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 47] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 47] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 47] := branch (capEnd (by decide))

private lemma row_5_1_7 : certified 120097846195832245 114543057647692800 [31, 47] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 47] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (takeCase row_5_1_7 (capEnd (by decide)))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 459205293010945 452897618374656 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 47] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 340700701266185 336618611779464 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 47] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 47] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_6 : certified 99211264248730985 94871532503284488 [31, 47] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 47] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (takeCase row_5_2_6 (capEnd (by decide))))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 47] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 47] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [31, 47] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 47] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 47] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [31, 47] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 47] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [31, 47] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 47] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [31, 47] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 47] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [31, 47] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 47] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 47] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 314193095218015 309064050647040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 47] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 47] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 47] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [31, 47] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 47] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 47] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 47] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [31, 47] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 47] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 47] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_3_2_1 : certified 2714615264927345 2679759877114880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 47] := branch (takeCase row_6_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [31, 47] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 47] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1_1 : certified 2242508262331285 2209727644025856 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 47] := branch (takeCase row_6_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [31, 47] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 47] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [31, 47] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 47] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 47] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 47] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 47] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 47] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 47] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_3_1 : certified 2248393252668355 2213566881792000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 47] := branch (takeCase row_7_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [31, 47] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 47] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_2 : certified 2503409500608055 2468942803918080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 47] := branch (takeCase row_7_2_1_1 (takeCase row_7_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_2_2_1 : certified 1857368339160815 1833266694282240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 47] := branch (takeCase row_7_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [31, 47] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 47] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1_1 : certified 1534347758437195 1511907945676800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 47] := branch (takeCase row_7_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 47] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 47] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 47] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 47] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 47] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 47] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 47] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_8_1_1_2 : certified 1712859131994985 1684842860223360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 47] := branch (takeCase row_8_1_1_1 (takeCase row_8_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_8_1_2_1 : certified 1270830968899505 1251048139246080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 47] := branch (takeCase row_8_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 47] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 47] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1049816887351765 1034320450747392 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 47] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 47] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 47] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 47] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 47] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 47] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 47] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 47] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 718295765030155 705835478261760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 47] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 47] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 47] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 47] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 47] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 47] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 47] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_9_5 : certified 131288951464929635 120105075267814560 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 47] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (takeCase row_9_5 (capEnd (by decide)))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 47] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 47] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 47] := branch (capEnd (by decide))

private lemma row_10_2_2 : certified 131633491649558405 125865216633542316 [31, 47] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 47] := branch (takeCase row_10_2_1 (takeCase row_10_2_2 (capEnd (by decide))))

private lemma row_10_3_1 : certified 108740710493113465 103801930022565120 [31, 47] := branch (capEnd (by decide))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 47] := branch (takeCase row_10_3_1 (capEnd (by decide)))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 47] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_11_1_2 : certified 90065020602329435 85892273818209600 [31, 47] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 47] := branch (takeCase row_11_1_1 (takeCase row_11_1_2 (capEnd (by decide))))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [31, 47] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 47] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 47] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [31, 47] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 47] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 47] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 31, 47] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 47] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 47] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 47] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 47, 57, 65, 69, 93, 95, 115, 141, 155, 195, 235, 247, 285, 299, 345, 403, 437, 465, 589, 611, 705, 713, 741, 893, 897, 1081, 1209, 1235, 1311, 1457, 1495, 1767, 1833, 2015, 2139, 2185, 2679, 2945, 3055, 3243, 3565, 3705, 4371, 4465, 4485, 5405, 5681, 6045, 6555, 7285, 7657, 8835, 9165, 9269, 10695, 11609, 13395, 13547, 14053, 16215, 17043, 18941, 20539, 21855, 22971, 27683, 27807, 28405, 33511, 34827, 38285, 40641, 42159, 46345, 56823, 58045, 61617, 67735, 70265, 83049, 85215, 94705, 100533, 102695, 114855, 138415, 139035, 167555, 174135, 176111, 203205, 210795, 267007, 284115, 308085, 359879, 415245, 435643, 502665, 528333, 636709, 801021, 880555, 1079637, 1306929, 1335035, 1799395, 1910127, 2178215, 2641665, 3183545, 4005105, 5398185, 6534645, 8277217, 9550635, 24831651, 41386085]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 124158255 31 31 123567825 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*47^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*47^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 47 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 124158255 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 47))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 49^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 49^8 ≤ m := by
      rw [show 49^8=49^7*49 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 124158255*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*47^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 47)]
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
  have lim : 3*N*49^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 124158255 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*47^(h-1)*m
  have en : 3*N*m = 124158255*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (24831651*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 124158255*M = 24831651*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (24831651*M) := (show Odd 24831651 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 47 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (47, 1, false)] 49 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*47^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := caseK
