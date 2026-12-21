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
private lemma z_1_1_1_1_11_49 : safe 57406505 56770560 1 49 48 :=
  scan_sound 57406505 56770560 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(859827613,54),(3,0),(469862969,50),(65,0),(3,0),(85701815,44),(1217248849,43),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1044904195,32),(3,0),(503710463,29),(7,0),(3,0),(115,0),(377025559,26),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_145 : safe 57406505 56770560 1 145 18 :=
  scan_sound 57406505 56770560 1 145 [(5,0),(3,0),(366962249,23),(95,0),(3,0),(5,0),(553939297,20),(3,0),(7,0),(1570325599,19),(3,0),(568905275,18),(13,0),(3,0),(1790382353,17),(5,0),(3,0),(126585359,15)] (by decide)
private lemma b_1_1_1_1_11 : barrier 57406505 56770560 1 := block (n:=66) (join z_1_1_1_1_11_49 z_1_1_1_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_49 : safe 57406505 56770560 2 49 48 :=
  scan_sound 57406505 56770560 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(74719389373,0),(3,0),(4874666821,0),(38763407821,0),(3,0),(65,0),(123700571893,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(179096814973,0),(3,0),(154336735957,0),(7,0),(3,0),(195909534061,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_145 : safe 57406505 56770560 2 145 18 :=
  scan_sound 57406505 56770560 2 145 [(5,0),(3,0),(115606068709,0),(203628665005,0),(3,0),(5,0),(175577730709,0),(3,0),(7,0),(95,0),(3,0),(163106653261,0),(13,0),(3,0),(186393873013,0),(5,0),(3,0),(337756931893,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 57406505 56770560 2 := block (n:=66) (join z_1_1_1_1_12_49 z_1_1_1_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_49 : safe 57406505 56770560 3 49 48 :=
  scan_sound 57406505 56770560 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(5014425203677,0),(3,0),(11273959201121,0),(65,0),(3,0),(12241129018607,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(18165526641667,0),(3,0),(9520582651847,0),(7,0),(3,0),(115,0),(25676925159439,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_145 : safe 57406505 56770560 3 145 18 :=
  scan_sound 57406505 56770560 3 145 [(5,0),(3,0),(5211876344849,0),(1235,0),(3,0),(5,0),(5083133524057,0),(3,0),(7,0),(39115211648743,0),(3,0),(21148089425387,0),(13,0),(3,0),(57851623031273,0),(5,0),(3,0),(3931282406519,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 57406505 56770560 3 := block (n:=66) (join z_1_1_1_1_13_49 z_1_1_1_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_49 : safe 57406505 56770560 4 49 48 :=
  scan_sound 57406505 56770560 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(558419418338557,0),(3,0),(185771805450061,0),(728016372709405,0),(3,0),(883822415498893,0),(1389271447241389,0),(3,0),(58243800313789,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(186307014623869,0),(3,0),(2152372701161581,0),(7,0),(3,0),(113495614582621,0),(151529223611149,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_145 : safe 57406505 56770560 4 145 18 :=
  scan_sound 57406505 56770560 4 145 [(5,0),(3,0),(4313688221887117,0),(481086228850141,0),(3,0),(5,0),(2298156886873069,0),(3,0),(7,0),(4085567556978925,0),(3,0),(7275401313615133,0),(13,0),(3,0),(6792794476601773,0),(5,0),(3,0),(5792071021702957,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 57406505 56770560 4 := block (n:=66) (join z_1_1_1_1_14_49 z_1_1_1_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_49 : safe 57406505 56770560 5 49 43 :=
  scan_sound 57406505 56770560 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(79835174543247901,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(139958604344386369,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0),(101588717517586511,0),(7,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 57406505 56770560 5 := block (n:=43) z_1_1_1_1_15_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_49 : safe 57406505 56770560 6 49 9 :=
  scan_sound 57406505 56770560 6 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 57406505 56770560 6 := block (n:=9) z_1_1_1_1_16_49 (by decide)
private lemma row_1_1_1_1_1 : certified 57406505 56770560 [] := by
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
private lemma z_1_1_1_1_21_49 : safe 2698105735 2669399040 1 49 48 :=
  scan_sound 2698105735 2669399040 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(51650967539,1),(3,0),(20141562391,0),(65,0),(3,0),(43979741689,0),(21131864447,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(28797578093,0),(3,0),(42328942129,0),(7,0),(3,0),(115,0),(13191071897,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_145 : safe 2698105735 2669399040 1 145 22 :=
  scan_sound 2698105735 2669399040 1 145 [(5,0),(3,0),(29325423367,0),(95,0),(3,0),(5,0),(73588374383,0),(3,0),(7,0),(52609774289,0),(3,0),(49469891509,0),(13,0),(3,0),(49031781055,0),(5,0),(3,0),(79975803937,0),(65,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 2698105735 2669399040 1 := block (n:=70) (join z_1_1_1_1_21_49 z_1_1_1_1_21_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_49 : safe 2698105735 2669399040 2 49 48 :=
  scan_sound 2698105735 2669399040 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(1367391382739,0),(3,0),(3142319958731,0),(4577294064323,0),(3,0),(65,0),(2548269948443,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8522974709267,0),(3,0),(4946328302651,0),(7,0),(3,0),(9293593708835,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_145 : safe 2698105735 2669399040 2 145 22 :=
  scan_sound 2698105735 2669399040 2 145 [(5,0),(3,0),(8602150692395,0),(11915846313443,0),(3,0),(5,0),(7161507396731,0),(3,0),(7,0),(95,0),(3,0),(5824010623043,0),(13,0),(3,0),(8729076325019,0),(5,0),(3,0),(13338971496923,0),(17045863300715,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 2698105735 2669399040 2 := block (n:=70) (join z_1_1_1_1_22_49 z_1_1_1_1_22_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_49 : safe 2698105735 2669399040 3 49 48 :=
  scan_sound 2698105735 2669399040 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(150885178674611,0),(3,0),(233326914906991,0),(65,0),(3,0),(458841932777281,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(914069383370861,0),(3,0),(333087497579497,0),(7,0),(3,0),(115,0),(622650145570337,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_145 : safe 2698105735 2669399040 3 145 22 :=
  scan_sound 2698105735 2669399040 3 145 [(5,0),(3,0),(1410155453202367,0),(1235,0),(3,0),(5,0),(448726424368631,0),(3,0),(7,0),(813907300218569,0),(3,0),(1673582691136261,0),(13,0),(3,0),(513797213143399,0),(5,0),(3,0),(2239131180183097,0),(65,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 2698105735 2669399040 3 := block (n:=70) (join z_1_1_1_1_23_49 z_1_1_1_1_23_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_49 : safe 2698105735 2669399040 4 49 48 :=
  scan_sound 2698105735 2669399040 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(20331022141701779,0),(3,0),(23340508613023043,0),(46951382168930675,0),(3,0),(52598460743943683,0),(34999377440327651,0),(3,0),(11383480752723923,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(50285659160856851,0),(3,0),(32145721550212643,0),(7,0),(3,0),(29383667494966835,0),(101612826415766915,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_145 : safe 2698105735 2669399040 4 145 11 :=
  scan_sound 2698105735 2669399040 4 145 [(5,0),(3,0),(56789678092542467,0),(104765068434134963,0),(3,0),(5,0),(207039706064744099,0),(3,0),(7,0),(240098044877184419,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 2698105735 2669399040 4 := block (n:=59) (join z_1_1_1_1_24_49 z_1_1_1_1_24_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_49 : safe 2698105735 2669399040 5 49 11 :=
  scan_sound 2698105735 2669399040 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 2698105735 2669399040 5 := block (n:=11) z_1_1_1_1_25_49 (by decide)
private lemma b_1_1_1_1_26 : barrier 2698105735 2669399040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 2698105735 2669399040 [] := by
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

private lemma row_1_1_1_1 : certified 1221415 1182720 [47] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 275626499891 (by decide)) (takeCase (fun _ => quick 21369809541181 (by decide)) (takeCase (fun _ => quick 215 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_49 : safe 2468479715 2442424320 1 49 48 :=
  scan_sound 2468479715 2442424320 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(43390123351,0),(3,0),(10340960555,0),(65,0),(3,0),(23128230821,0),(7959683443,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(43640989321,0),(3,0),(634342013,0),(7,0),(3,0),(115,0),(6417480133,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_145 : safe 2468479715 2442424320 1 145 22 :=
  scan_sound 2468479715 2442424320 1 145 [(5,0),(3,0),(50835588443,0),(95,0),(3,0),(5,0),(55171146403,0),(3,0),(7,0),(32947601053,0),(3,0),(72173244977,0),(13,0),(3,0),(60352207283,0),(5,0),(3,0),(17754965933,0),(65,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2468479715 2442424320 1 := block (n:=70) (join z_1_1_1_2_11_49 z_1_1_1_2_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_49 : safe 2468479715 2442424320 2 49 48 :=
  scan_sound 2468479715 2442424320 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(2076341807287,0),(3,0),(1723796193871,0),(108394285543,0),(3,0),(65,0),(1176102575455,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1701028685047,0),(3,0),(7555463624959,0),(7,0),(3,0),(3320628756679,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_145 : safe 2468479715 2442424320 2 145 22 :=
  scan_sound 2468479715 2442424320 2 145 [(5,0),(3,0),(9931061428783,0),(10334267504263,0),(3,0),(5,0),(10731782044735,0),(3,0),(7,0),(95,0),(3,0),(129231300967,0),(13,0),(3,0),(2810215444447,0),(5,0),(3,0),(2719756408351,0),(7550205757807,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2468479715 2442424320 2 := block (n:=70) (join z_1_1_1_2_12_49 z_1_1_1_2_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_49 : safe 2468479715 2442424320 3 49 48 :=
  scan_sound 2468479715 2442424320 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(168563836768279,0),(3,0),(485307172567715,0),(65,0),(3,0),(480763473795149,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(785239000608649,0),(3,0),(1013675409695957,0),(7,0),(3,0),(115,0),(907303025803693,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_145 : safe 2468479715 2442424320 3 145 22 :=
  scan_sound 2468479715 2442424320 3 145 [(5,0),(3,0),(661262112305843,0),(1235,0),(3,0),(5,0),(51070366114699,0),(3,0),(7,0),(1581635541037621,0),(3,0),(1982048201750849,0),(13,0),(3,0),(1128068930414651,0),(5,0),(3,0),(647124380844773,0),(65,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2468479715 2442424320 3 := block (n:=70) (join z_1_1_1_2_13_49 z_1_1_1_2_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_49 : safe 2468479715 2442424320 4 49 48 :=
  scan_sound 2468479715 2442424320 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(15339409373279095,0),(3,0),(9800084655266407,0),(40305107216682199,0),(3,0),(30353863532750887,0),(19149848202302599,0),(3,0),(39288064298120119,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(44010186848693239,0),(3,0),(123284591130371527,0),(7,0),(3,0),(51781487168955031,0),(36720583351063975,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_145 : safe 2468479715 2442424320 4 145 12 :=
  scan_sound 2468479715 2442424320 4 145 [(5,0),(3,0),(75755375233616935,0),(51364663159084567,0),(3,0),(5,0),(97738938128672839,0),(3,0),(7,0),(319912033116321607,0),(3,0),(265550326893837271,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2468479715 2442424320 4 := block (n:=60) (join z_1_1_1_2_14_49 z_1_1_1_2_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_49 : safe 2468479715 2442424320 5 49 12 :=
  scan_sound 2468479715 2442424320 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 2468479715 2442424320 5 := block (n:=12) z_1_1_1_2_15_49 (by decide)
private lemma b_1_1_1_2_16 : barrier 2468479715 2442424320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2468479715 2442424320 [] := by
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

private lemma row_1_1_1_2 : certified 52520845 50883840 [47] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 15020809913 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 43840025903129 (by decide)) (takeCase (fun _ => quick 408337663204663 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_11_49 : safe 106144627745 105025536000 1 49 48 :=
  scan_sound 106144627745 105025536000 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(818095920517,0),(3,0),(831865723649,0),(65,0),(3,0),(1659188554607,0),(538020812761,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1735965468187,0),(3,0),(539383129079,0),(7,0),(3,0),(115,0),(1313484899791,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_11_145 : safe 106144627745 105025536000 1 145 23 :=
  scan_sound 106144627745 105025536000 1 145 [(5,0),(3,0),(2138842253201,0),(95,0),(3,0),(5,0),(1254674551657,0),(3,0),(7,0),(1386582593623,0),(3,0),(2582987369747,0),(13,0),(3,0),(2334590812313,0),(5,0),(3,0),(3737724490631,0),(65,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_1_3_11 : barrier 106144627745 105025536000 1 := block (n:=71) (join z_1_1_1_3_11_49 z_1_1_1_3_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_12_49 : safe 106144627745 105025536000 2 49 48 :=
  scan_sound 106144627745 105025536000 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(3320311396261,0),(3,0),(175981745418349,0),(122501893899061,0),(3,0),(65,0),(207985945020829,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(273169044884581,0),(3,0),(241644946525309,0),(7,0),(3,0),(184401896536021,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_12_145 : safe 106144627745 105025536000 2 145 23 :=
  scan_sound 106144627745 105025536000 2 145 [(5,0),(3,0),(392428243009549,0),(216422197020949,0),(3,0),(5,0),(349252684285501,0),(3,0),(7,0),(95,0),(3,0),(41534136725941,0),(13,0),(3,0),(259001245597981,0),(5,0),(3,0),(83072962765789,0),(556739751400909,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_1_3_12 : barrier 106144627745 105025536000 2 := block (n:=71) (join z_1_1_1_3_12_49 z_1_1_1_3_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_13_49 : safe 106144627745 105025536000 3 49 48 :=
  scan_sound 106144627745 105025536000 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(2303242935209413,0),(3,0),(19501112209996649,0),(65,0),(3,0),(15640700292240743,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(31238625879736603,0),(3,0),(10668803748867839,0),(7,0),(3,0),(115,0),(47980604619080071,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_13_145 : safe 106144627745 105025536000 3 145 23 :=
  scan_sound 106144627745 105025536000 3 145 [(5,0),(3,0),(49241966263471001,0),(1235,0),(3,0),(5,0),(66319669536463393,0),(3,0),(7,0),(12565359998420767,0),(3,0),(70993303481453123,0),(13,0),(3,0),(14264729467445297,0),(5,0),(3,0),(37167976611442991,0),(65,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_1_3_13 : barrier 106144627745 105025536000 3 := block (n:=71) (join z_1_1_1_3_13_49 z_1_1_1_3_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_14_49 : safe 106144627745 105025536000 4 49 16 :=
  scan_sound 106144627745 105025536000 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_1_1_3_14 : barrier 106144627745 105025536000 4 := block (n:=16) z_1_1_1_3_14_49 (by decide)
private lemma b_1_1_1_3_15 : barrier 106144627745 105025536000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_3_16 : barrier 106144627745 105025536000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_3_1 : certified 106144627745 105025536000 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_3_11
  · exact b_1_1_1_3_12
  · exact b_1_1_1_3_13
  · exact b_1_1_1_3_14
  · exact b_1_1_1_3_15
  · exact b_1_1_1_3_16

private lemma row_1_1_1_3 : certified 2258396335 2188032000 [47] := branch (takeCase row_1_1_1_3_1 (takeCase (fun _ => quick 431791364267 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 794591806613963 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 97111042405 94085402880 [47] := branch (takeCase (fun _ => quick 858083974831 (by decide)) (takeCase (fun _ => quick 20191368573569 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 4175774823415 4045672350720 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 179558317406845 173963911107840 [47] := branch (takeCase (fun _ => quick 1332813774486823 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [43, 47] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_49 : safe 1320349615 1308088320 1 49 48 :=
  scan_sound 1320349615 1308088320 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(11790775393,0),(9159867863,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4479129077,0),(3,0),(32972520793,1),(7,0),(3,0),(115,0),(8142810113,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_145 : safe 1320349615 1308088320 1 145 35 :=
  scan_sound 1320349615 1308088320 1 145 [(5,0),(3,0),(25365244063,0),(95,0),(3,0),(5,0),(14157937991,0),(3,0),(7,0),(23006872313,0),(3,0),(3794793853,0),(13,0),(3,0),(26419382551,0),(5,0),(3,0),(2523154633,0),(65,0),(3,0),(5,0),(11,0),(3,0),(48387425077,0),(38728027211,0),(3,0),(43312137487,0),(40026653213,0),(3,0),(7,0),(5,0),(3,0),(11,0),(53997828713,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1320349615 1308088320 1 := block (n:=83) (join z_1_1_2_1_11_49 z_1_1_2_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_49 : safe 1320349615 1308088320 2 49 48 :=
  scan_sound 1320349615 1308088320 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(1636677735635,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3121300858763,0),(3,0),(1246682127347,0),(7,0),(3,0),(3794448646427,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_145 : safe 1320349615 1308088320 2 145 35 :=
  scan_sound 1320349615 1308088320 2 145 [(5,0),(3,0),(4341281682275,0),(569261349851,0),(3,0),(5,0),(401551648307,0),(3,0),(7,0),(95,0),(3,0),(1100129700155,0),(13,0),(3,0),(3227891643731,0),(5,0),(3,0),(6724418221715,0),(6338163610019,0),(3,0),(5,0),(11,0),(3,0),(65,0),(8025375372299,0),(3,0),(95,0),(848054030843,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1320349615 1308088320 2 := block (n:=83) (join z_1_1_2_1_12_49 z_1_1_2_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_49 : safe 1320349615 1308088320 3 49 48 :=
  scan_sound 1320349615 1308088320 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(529639699106549,0),(3,0),(27486668712913,0),(7,0),(3,0),(115,0),(104330272635593,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_145 : safe 1320349615 1308088320 3 145 35 :=
  scan_sound 1320349615 1308088320 3 145 [(5,0),(3,0),(392189814525463,0),(1235,0),(3,0),(5,0),(237828018086159,0),(3,0),(7,0),(582856365488561,0),(3,0),(2076002124109,0),(13,0),(3,0),(513584216387071,0),(5,0),(3,0),(224269025772193,0),(65,0),(3,0),(5,0),(11,0),(3,0),(713273488949941,0),(792541571820491,0),(3,0),(1346951677455079,0),(1564032906944813,0),(3,0),(7,0),(5,0),(3,0),(11,0),(877613595515009,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1320349615 1308088320 3 := block (n:=83) (join z_1_1_2_1_13_49 z_1_1_2_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_49 : safe 1320349615 1308088320 4 49 48 :=
  scan_sound 1320349615 1308088320 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(15210428942399963,0),(3,0),(33744512111271755,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(63402054571575947,0),(3,0),(64553705974008347,0),(7,0),(3,0),(13296862263191723,0),(86094702286340219,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_145 : safe 1320349615 1308088320 4 145 23 :=
  scan_sound 1320349615 1308088320 4 145 [(5,0),(3,0),(98079644596430075,0),(12120596796050987,0),(3,0),(5,0),(131746621972800155,0),(3,0),(7,0),(81874286737489307,0),(3,0),(6207056297347307,0),(13,0),(3,0),(149809405671211739,0),(5,0),(3,0),(267371189410154843,0),(23458338101583227,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1320349615 1308088320 4 := block (n:=71) (join z_1_1_2_1_14_49 z_1_1_2_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_49 : safe 1320349615 1308088320 5 49 16 :=
  scan_sound 1320349615 1308088320 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1320349615 1308088320 5 := block (n:=16) z_1_1_2_1_15_49 (by decide)
private lemma b_1_1_2_1_16 : barrier 1320349615 1308088320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1320349615 1308088320 [] := by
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
private lemma z_1_1_2_1_21_49 : safe 62056431905 61507402880 1 49 48 :=
  scan_sound 62056431905 61507402880 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1432854642459,0),(3,0),(130783968503,0),(7,0),(3,0),(115,0),(1617842473679,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_145 : safe 62056431905 61507402880 1 145 41 :=
  scan_sound 62056431905 61507402880 1 145 [(5,0),(3,0),(1037843286929,0),(95,0),(3,0),(5,0),(1824124246633,0),(3,0),(7,0),(451965058903,0),(3,0),(769080815123,0),(13,0),(3,0),(513727945625,0),(5,0),(3,0),(1406130343559,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1340200244699,0),(520915741861,0),(3,0),(2073438578465,0),(1837231364979,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2501849162983,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2404731749691,0),(3,0)] (by decide)
private lemma b_1_1_2_1_21 : barrier 62056431905 61507402880 1 := block (n:=89) (join z_1_1_2_1_21_49 z_1_1_2_1_21_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_49 : safe 62056431905 61507402880 2 49 48 :=
  scan_sound 62056431905 61507402880 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(33955619745637,0),(3,0),(193426098368381,0),(7,0),(3,0),(17794388709973,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_145 : safe 62056431905 61507402880 2 145 41 :=
  scan_sound 62056431905 61507402880 2 145 [(5,0),(3,0),(136822381152013,0),(233013808679317,0),(3,0),(5,0),(110029870980541,0),(3,0),(7,0),(95,0),(3,0),(142662886652085,0),(13,0),(3,0),(247535281560221,0),(5,0),(3,0),(271731823752285,0),(93394653682381,0),(3,0),(5,0),(11,0),(3,0),(65,0),(277908060005605,0),(3,0),(95,0),(178223810430709,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(287479890698149,0),(3,0)] (by decide)
private lemma b_1_1_2_1_22 : barrier 62056431905 61507402880 2 := block (n:=89) (join z_1_1_2_1_22_49 z_1_1_2_1_22_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_49 : safe 62056431905 61507402880 3 49 48 :=
  scan_sound 62056431905 61507402880 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(23812422706567707,0),(3,0),(11640031637523455,0),(7,0),(3,0),(115,0),(19374476157827719,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_145 : safe 62056431905 61507402880 3 145 41 :=
  scan_sound 62056431905 61507402880 3 145 [(5,0),(3,0),(37988328519627929,0),(1235,0),(3,0),(5,0),(43910856350174497,0),(3,0),(7,0),(29401601479724063,0),(3,0),(43300756488405827,0),(13,0),(3,0),(7189799094479153,0),(5,0),(3,0),(26292728971986479,0),(65,0),(3,0),(5,0),(11,0),(3,0),(12054035452538459,0),(14457676151606053,0),(3,0),(17737911190639817,0),(13945666179508579,0),(3,0),(7,0),(5,0),(3,0),(11,0),(89686994240990799,0),(3,0),(5,0),(7,0),(3,0),(13,0),(55709431793889403,0),(3,0)] (by decide)
private lemma b_1_1_2_1_23 : barrier 62056431905 61507402880 3 := block (n:=89) (join z_1_1_2_1_23_49 z_1_1_2_1_23_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_24_49 : safe 62056431905 61507402880 4 49 20 :=
  scan_sound 62056431905 61507402880 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_24 : barrier 62056431905 61507402880 4 := block (n:=20) z_1_1_2_1_24_49 (by decide)
private lemma b_1_1_2_1_25 : barrier 62056431905 61507402880 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_26 : barrier 62056431905 61507402880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_2 : certified 62056431905 61507402880 [] := by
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

private lemma row_1_1_2_1 : certified 28092545 27251840 [47] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 23002935314629 (by decide)) (takeCase (fun _ => quick 982192595667659 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 1207979435 1172448480 [47] := branch (takeCase (fun _ => quick 1536045857 (by decide)) (takeCase (fun _ => quick 390418112527 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 211020349995823 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 51943115705 50415904000 [47] := branch (takeCase (fun _ => quick 210383099363 (by decide)) (takeCase (fun _ => quick 1067286399629 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 2233553975315 2167884491360 [47] := branch (takeCase (fun _ => quick 15987647255849 (by decide)) (takeCase (fun _ => quick 744644096394375 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 96042820938545 93219033747840 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [43, 47] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_49 : safe 30368041145 30088396800 1 49 48 :=
  scan_sound 30368041145 30088396800 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(355084875841,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(26617902547,0),(3,0),(306568930319,0),(7,0),(3,0),(115,0),(386246568871,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_145 : safe 30368041145 30088396800 1 145 36 :=
  scan_sound 30368041145 30088396800 1 145 [(5,0),(3,0),(636167940281,0),(95,0),(3,0),(5,0),(771250203217,0),(3,0),(7,0),(36244778863,0),(3,0),(608029097867,0),(13,0),(3,0),(697137962753,0),(5,0),(3,0),(34349754911,0),(65,0),(3,0),(5,0),(11,0),(3,0),(406863084179,0),(798940692973,0),(3,0),(16365553097,0),(967720164331,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1013073668479,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 30368041145 30088396800 1 := block (n:=84) (join z_1_1_3_1_11_49 z_1_1_3_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_49 : safe 30368041145 30088396800 2 49 48 :=
  scan_sound 30368041145 30088396800 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(16323480124069,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(81946124116141,0),(3,0),(33529174696069,0),(7,0),(3,0),(88363747601821,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_145 : safe 30368041145 30088396800 2 145 36 :=
  scan_sound 30368041145 30088396800 2 145 [(5,0),(3,0),(30652875983509,0),(97838359974109,0),(3,0),(5,0),(114006666575941,0),(3,0),(7,0),(95,0),(3,0),(9811305161341,0),(13,0),(3,0),(153704395759141,0),(5,0),(3,0),(124150699445989,0),(124800582035029,0),(3,0),(5,0),(11,0),(3,0),(65,0),(218618791714861,0),(3,0),(95,0),(125025447735229,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 30368041145 30088396800 2 := block (n:=84) (join z_1_1_3_1_12_49 z_1_1_3_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_49 : safe 30368041145 30088396800 3 49 48 :=
  scan_sound 30368041145 30088396800 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2102117529618643,0),(3,0),(5534889111452759,0),(7,0),(3,0),(115,0),(24956312094751,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_145 : safe 30368041145 30088396800 3 145 36 :=
  scan_sound 30368041145 30088396800 3 145 [(5,0),(3,0),(18659348144366081,0),(1235,0),(3,0),(5,0),(1432297350629833,0),(3,0),(7,0),(23859895785367927,0),(3,0),(22097717426709563,0),(13,0),(3,0),(9690862637050457,0),(5,0),(3,0),(5746021579492871,0),(65,0),(3,0),(5,0),(11,0),(3,0),(28043570144208659,0),(27937422099844717,0),(3,0),(28639192998968753,0),(31430778084560731,0),(3,0),(7,0),(5,0),(3,0),(11,0),(32186315981566759,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 30368041145 30088396800 3 := block (n:=84) (join z_1_1_3_1_13_49 z_1_1_3_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_49 : safe 30368041145 30088396800 4 49 27 :=
  scan_sound 30368041145 30088396800 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 30368041145 30088396800 4 := block (n:=27) z_1_1_3_1_14_49 (by decide)
private lemma b_1_1_3_1_15 : barrier 30368041145 30088396800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 30368041145 30088396800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 30368041145 30088396800 [] := by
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

private lemma row_1_1_3_1 : certified 646128535 626841600 [47] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 114712911587 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 378104291175683 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 27783527005 26968435200 [47] := branch (takeCase (fun _ => quick 129689606023 (by decide)) (takeCase (fun _ => quick 3150033120809 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2291967191061641 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_3 : certified 1194691661215 1159656960000 [47] := branch (takeCase (fun _ => quick 10847287720981 (by decide)) (takeCase (fun _ => quick 135762616361723 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_4 : certified 51371741432245 49865263526400 [47] := branch (takeCase (fun _ => quick 230415021247 (by decide)) (takeCase (fun _ => quick 8653431761469041 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_5 : certified 2208984881586535 2144206345881600 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [43, 47] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 14860956305 14417406080 [47] := branch (takeCase (fun _ => quick 46488080603 (by decide)) (takeCase (fun _ => quick 1031496214165 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5872807902572661 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_4_2 : certified 639021121115 620276129760 [47] := branch (takeCase (fun _ => quick 5037577898513 (by decide)) (takeCase (fun _ => quick 79750637569663 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3 : certified 27477908207945 26672201248000 [47] := branch (takeCase (fun _ => quick 194623311111347 (by decide)) (takeCase (fun _ => quick 9548930011520701 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 1181550052941635 1146904981332320 [47] := branch (takeCase (fun _ => quick 7729943998574489 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [43, 47] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 341801995015 331600389120 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 14697485785645 14266353104640 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 631991888782735 613460719872000 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [43, 47] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7861445885345 7626808999040 [47] := branch (takeCase (fun _ => quick 18081120987179 (by decide)) (takeCase (fun _ => quick 686148424487877 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 338042173069835 328126123526880 [47] := branch (takeCase (fun _ => quick 285356785443329 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [43, 47] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 180813255362935 175416607027200 [47] := branch (takeCase (fun _ => quick 941709690491149 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [43, 47] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [43, 47] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 43, 47] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_49 : safe 1090723595 1081479168 1 49 48 :=
  scan_sound 1090723595 1081479168 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(40492566245,0),(7,0),(3,0),(23,0),(13669278829,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_145 : safe 1090723595 1081479168 1 145 46 :=
  scan_sound 1090723595 1081479168 1 145 [(5,0),(3,0),(23755383731,0),(19,0),(3,0),(5,0),(60858212155,0),(3,0),(7,0),(119034899461,0),(3,0),(88803561017,0),(13,0),(3,0),(162952533707,0),(5,0),(3,0),(10203850133,0),(13,0),(3,0),(5,0),(11,0),(3,0),(58755917201,0),(34679509999,0),(3,0),(91782340451,0),(38220672601,0),(3,0),(7,0),(5,0),(3,0),(11,0),(208407086773,0),(3,0),(5,0),(7,0),(3,0),(13,0),(35271160753,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1090723595 1081479168 1 := block (n:=94) (join z_1_2_1_1_11_49 z_1_2_1_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_49 : safe 1090723595 1081479168 2 49 48 :=
  scan_sound 1090723595 1081479168 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(1529809591927,0),(7,0),(3,0),(2281316886655,0),(13,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_145 : safe 1090723595 1081479168 2 145 46 :=
  scan_sound 1090723595 1081479168 2 145 [(5,0),(3,0),(2677408291111,0),(24196097674303,0),(3,0),(5,0),(22653339597751,0),(3,0),(7,0),(19,0),(3,0),(26273209554463,0),(13,0),(3,0),(10825754475607,0),(5,0),(3,0),(12783696614551,0),(31238580595303,0),(3,0),(5,0),(11,0),(3,0),(13,0),(10608078237871,0),(3,0),(19,0),(1166325508063,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(14026875080047,0),(3,0),(45893125129399,0),(56728116854599,0),(3,0),(28385085581119,0),(5,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1090723595 1081479168 2 := block (n:=94) (join z_1_2_1_1_12_49 z_1_2_1_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_49 : safe 1090723595 1081479168 3 49 48 :=
  scan_sound 1090723595 1081479168 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(602585460789245,0),(7,0),(3,0),(115,0),(499157151215509,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_145 : safe 1090723595 1081479168 3 145 46 :=
  scan_sound 1090723595 1081479168 3 145 [(5,0),(3,0),(594031623460811,0),(247,0),(3,0),(5,0),(348215879183203,0),(3,0),(7,0),(640160073005149,0),(3,0),(394092457956809,0),(13,0),(3,0),(834601761197459,0),(5,0),(3,0),(170986258302605,0),(13,0),(3,0),(5,0),(11,0),(3,0),(259982151724817,0),(1028811462344047,0),(3,0),(4430548335707,0),(452544009267241,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2377763227244269,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2299346390103409,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1090723595 1081479168 3 := block (n:=94) (join z_1_2_1_1_13_49 z_1_2_1_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_49 : safe 1090723595 1081479168 4 49 48 :=
  scan_sound 1090723595 1081479168 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(6940967019079039,0),(7,0),(3,0),(90238488951341263,0),(95054196445967455,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_145 : safe 1090723595 1081479168 4 145 27 :=
  scan_sound 1090723595 1081479168 4 145 [(5,0),(3,0),(364143949676195551,0),(60135279597477967,0),(3,0),(5,0),(145186323407019007,0),(3,0),(7,0),(722304012336571135,0),(3,0),(281877686875952143,0),(13,0),(3,0),(952375841433091903,0),(5,0),(3,0),(926644087541406655,0),(194179002674591071,0),(3,0),(5,0),(11,0),(3,0),(143665648817964079,0),(1257917510614383151,0),(3,0),(1459522691881798303,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1090723595 1081479168 4 := block (n:=75) (join z_1_2_1_1_14_49 z_1_2_1_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_49 : safe 1090723595 1081479168 5 49 17 :=
  scan_sound 1090723595 1081479168 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1090723595 1081479168 5 := block (n:=17) z_1_2_1_1_15_49 (by decide)
private lemma b_1_2_1_1_16 : barrier 1090723595 1081479168 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1090723595 1081479168 [] := by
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

private lemma row_1_2_1_1 : certified 23206885 22530816 [47] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 18830617601 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 92593626881633 (by decide)) (takeCase (fun _ => quick 4466119814336623 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_49 : safe 46901114585 46528183296 1 49 48 :=
  scan_sound 46901114585 46528183296 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(4011368250671,0),(7,0),(3,0),(23,0),(442519402951,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_145 : safe 46901114585 46528183296 1 145 48 :=
  scan_sound 46901114585 46528183296 1 145 [(5,0),(3,0),(373474133657,0),(19,0),(3,0),(5,0),(831579751729,0),(3,0),(7,0),(523513048207,0),(3,0),(3995851158827,0),(13,0),(3,0),(6334287350753,0),(5,0),(3,0),(512069607743,0),(13,0),(3,0),(5,0),(11,0),(3,0),(3218970433331,0),(6253098222925,0),(3,0),(4163917818281,0),(590603666827,0),(3,0),(7,0),(5,0),(3,0),(11,0),(8375513728159,0),(3,0),(5,0),(7,0),(3,0),(13,0),(994409238931,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(479298435011,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_241 : safe 46901114585 46528183296 1 241 6 :=
  scan_sound 46901114585 46528183296 1 241 [(3395205685213,0),(3,0),(5,0),(13,0),(3,0),(9447630791063,0)] (by decide)
private lemma b_1_2_1_2_11 : barrier 46901114585 46528183296 1 := block (n:=102) (join z_1_2_1_2_11_49 (join z_1_2_1_2_11_145 z_1_2_1_2_11_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_49 : safe 46901114585 46528183296 2 49 48 :=
  scan_sound 46901114585 46528183296 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(63752921628901,0),(7,0),(3,0),(343478557951741,0),(13,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_145 : safe 46901114585 46528183296 2 145 48 :=
  scan_sound 46901114585 46528183296 2 145 [(5,0),(3,0),(707902272463093,0),(633737760314941,0),(3,0),(5,0),(296176446625957,0),(3,0),(7,0),(19,0),(3,0),(1078046271900637,0),(13,0),(3,0),(1240967199346309,0),(5,0),(3,0),(1259093711009605,0),(618251507678389,0),(3,0),(5,0),(11,0),(3,0),(13,0),(691317047736205,0),(3,0),(19,0),(129955248563485,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1967430537654733,0),(3,0),(798580114964389,0),(258975621569365,0),(3,0),(2486529184512829,0),(5,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_241 : safe 46901114585 46528183296 2 241 6 :=
  scan_sound 46901114585 46528183296 2 241 [(1387897282573741,0),(3,0),(5,0),(13,0),(3,0),(43,0)] (by decide)
private lemma b_1_2_1_2_12 : barrier 46901114585 46528183296 2 := block (n:=102) (join z_1_2_1_2_12_49 (join z_1_2_1_2_12_145 z_1_2_1_2_12_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_49 : safe 46901114585 46528183296 3 49 48 :=
  scan_sound 46901114585 46528183296 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(95192328514925687,0),(7,0),(3,0),(115,0),(8994958333447999,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_145 : safe 46901114585 46528183296 3 145 48 :=
  scan_sound 46901114585 46528183296 3 145 [(5,0),(3,0),(15142648616863457,0),(247,0),(3,0),(5,0),(11718094965534121,0),(3,0),(7,0),(17649490415246743,0),(3,0),(10952052235736027,0),(13,0),(3,0),(1123810622299193,0),(5,0),(3,0),(45771768091320359,0),(13,0),(3,0),(5,0),(11,0),(3,0),(276791619928830899,0),(51468653085114829,0),(3,0),(13795000778914961,0),(51509138959694587,0),(3,0),(7,0),(5,0),(3,0),(11,0),(342494039030137159,0),(3,0),(5,0),(7,0),(3,0),(13,0),(8719531922437843,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_241 : safe 46901114585 46528183296 3 241 6 :=
  scan_sound 46901114585 46528183296 3 241 [(518871438233102461,0),(3,0),(5,0),(13,0),(3,0),(514857527040633647,0)] (by decide)
private lemma b_1_2_1_2_13 : barrier 46901114585 46528183296 3 := block (n:=102) (join z_1_2_1_2_13_49 (join z_1_2_1_2_13_145 z_1_2_1_2_13_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_14_49 : safe 46901114585 46528183296 4 49 23 :=
  scan_sound 46901114585 46528183296 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_2_14 : barrier 46901114585 46528183296 4 := block (n:=23) z_1_2_1_2_14_49 (by decide)
private lemma b_1_2_1_2_15 : barrier 46901114585 46528183296 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_2_16 : barrier 46901114585 46528183296 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_2_1 : certified 46901114585 46528183296 [] := by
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

private lemma row_1_2_1_2 : certified 997896055 969337152 [47] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ => quick 998127223427 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3053319525206051 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 42909530365 41682009600 [47] := branch (takeCase (fun _ => quick 319228131751 (by decide)) (takeCase (fun _ => quick 17590392180233 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1845109805695 1792326924864 [47] := branch (takeCase (fun _ => quick 44564394211957 (by decide)) (takeCase (fun _ => quick 2495066431087067 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 79339721644885 77070058281216 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [43, 47] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_2_1 : certified 533758355 519147552 [47] := branch (takeCase (fun _ => quick 5109860009 (by decide)) (takeCase (fun _ => quick 444300202471 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 451730846393671 (by decide)) (takeCase (fun _ => quick 120258698819702633 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_2_2 : certified 22951609265 22335143544 [47] := branch (takeCase (fun _ => quick 1061800821755 (by decide)) (takeCase (fun _ => quick 42499282369333 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 75480206406035653 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_3 : certified 986919198395 960422971200 [47] := branch (takeCase (fun _ => quick 2622085928177 (by decide)) (takeCase (fun _ => quick 211822923852511 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_4 : certified 42437525530985 41298199560408 [47] := branch (takeCase (fun _ => quick 1056760941268307 (by decide)) (takeCase (fun _ => quick 62861648989443541 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5 : certified 1824813597832355 1775822592896352 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [43, 47] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 12276442165 11941332480 [47] := branch (takeCase (fun _ => quick 49537226047 (by decide)) (takeCase (fun _ => quick 995639943665 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 7138964561554769 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_2 : certified 527887013095 513748690560 [47] := branch (takeCase (fun _ => quick 4739190001981 (by decide)) (takeCase (fun _ => quick 210576020776019 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 22699141563085 22091465088000 [47] := branch (takeCase (fun _ => quick 31654599174199 (by decide)) (takeCase (fun _ => quick 3957959946129017 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 976063087212655 949933270177920 [47] := branch (takeCase (fun _ => quick 8492014015901221 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [43, 47] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 282358169795 274651585824 [47] := branch (takeCase (fun _ => quick 7310705764121 (by decide)) (takeCase (fun _ => quick 431124790644343 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 12141401301185 11816260271928 [47] := branch (takeCase (fun _ => quick 127271570164043 (by decide)) (takeCase (fun _ => quick 10879701190954405 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 522080255950955 508105433774400 [47] := branch (takeCase (fun _ => quick 3834868535119073 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [43, 47] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6494237905285 6316987412736 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 279252229927255 271774026643392 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [43, 47] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 149367471821555 145290711431712 [47] := branch (takeCase (fun _ => quick 1127150339404937 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [43, 47] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [43, 47] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 43, 47] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_49 : safe 20723748305 20550942720 1 49 48 :=
  scan_sound 20723748305 20550942720 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(412989123979,0),(3,0),(527637736487,0),(7,0),(3,0),(115,0),(53606291839,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_145 : safe 20723748305 20550942720 1 145 48 :=
  scan_sound 20723748305 20550942720 1 145 [(5,0),(3,0),(537714147809,0),(95,0),(3,0),(5,0),(141549631801,0),(3,0),(7,0),(530463430279,0),(3,0),(301665171971,0),(13,0),(3,0),(535675860329,0),(5,0),(3,0),(119697852599,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(113468727371,0),(308985638965,0),(3,0),(308178161009,0),(648395234659,0),(3,0),(7,0),(5,0),(3,0),(11,0),(164736337687,0),(3,0),(5,0),(7,0),(3,0),(13,0),(891650645419,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(173227748699,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 20723748305 20550942720 1 := block (n:=96) (join z_1_3_1_1_11_49 z_1_3_1_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_49 : safe 20723748305 20550942720 2 49 48 :=
  scan_sound 20723748305 20550942720 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(27515753630965,0),(3,0),(49727802379405,0),(7,0),(3,0),(19259790326629,0),(65,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_145 : safe 20723748305 20550942720 2 145 48 :=
  scan_sound 20723748305 20550942720 2 145 [(5,0),(3,0),(14218792447261,0),(76031096516773,0),(3,0),(5,0),(67864512614989,0),(3,0),(7,0),(95,0),(3,0),(4241478167365,0),(13,0),(3,0),(62474754888493,0),(5,0),(3,0),(13072905228781,0),(905,0),(3,0),(5,0),(11,0),(3,0),(65,0),(20483586218101,0),(3,0),(95,0),(123960658303621,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(115247289532597,0),(3,0),(48530862859597,0),(5086672724605,0),(3,0),(66658188564901,0),(5,0),(3,0),(95,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 20723748305 20550942720 2 := block (n:=96) (join z_1_3_1_1_12_49 z_1_3_1_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_49 : safe 20723748305 20550942720 3 49 48 :=
  scan_sound 20723748305 20550942720 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8217012252162187,0),(3,0),(877476046934447,0),(7,0),(3,0),(115,0),(3074937524901559,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_145 : safe 20723748305 20550942720 3 145 48 :=
  scan_sound 20723748305 20550942720 3 145 [(5,0),(3,0),(8852247666274409,0),(1235,0),(3,0),(5,0),(9699204372410737,0),(3,0),(7,0),(16022161779971023,0),(3,0),(12862502121760307,0),(13,0),(3,0),(11248160284028033,0),(5,0),(3,0),(11009016034587359,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(11336297482445003,0),(13634367816978613,0),(3,0),(4845325198125977,0),(22353925758834259,0),(3,0),(7,0),(5,0),(3,0),(11,0),(23288868548242687,0),(3,0),(5,0),(7,0),(3,0),(13,0),(16614592156781803,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 20723748305 20550942720 3 := block (n:=96) (join z_1_3_1_1_13_49 z_1_3_1_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_49 : safe 20723748305 20550942720 4 49 31 :=
  scan_sound 20723748305 20550942720 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 20723748305 20550942720 4 := block (n:=31) z_1_3_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_15_49 : safe 20723748305 20550942720 5 49 1 :=
  scan_sound 20723748305 20550942720 5 49 [(7,0)] (by decide)
private lemma b_1_3_1_1_15 : barrier 20723748305 20550942720 5 := block (n:=1) z_1_3_1_1_15_49 (by decide)
private lemma b_1_3_1_1_16 : barrier 20723748305 20550942720 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 20723748305 20550942720 [] := by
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

private lemma row_1_3_1_1 : certified 440930815 428144640 [47] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 173258644763 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 279134725054523 (by decide)) (takeCase (fun _ => quick 18405736430318005 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_2 : certified 18960025045 18419950080 [47] := branch (takeCase (fun _ => quick 45695817823 (by decide)) (takeCase (fun _ => quick 2128202146001 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 10344538974863921 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_3 : certified 815281076935 792067584000 [47] := branch (takeCase (fun _ => quick 5979875031709 (by decide)) (takeCase (fun _ => quick 316408243925747 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4 : certified 35057086308205 34058915842560 [47] := branch (takeCase (fun _ => quick 160195050775639 (by decide)) (takeCase (fun _ => quick 11870404274224217 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 1507454711252815 1464533390960640 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [43, 47] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 10141408745 9865166080 [47] := branch (takeCase (fun _ => quick 63879898067 (by decide)) (takeCase (fun _ => quick 904882421405 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2898523030978429 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 436080576035 424426349760 [47] := branch (takeCase (fun _ => quick 2215904600825 (by decide)) (takeCase (fun _ => quick 130703638058263 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 18751464769505 18250557248000 [47] := branch (takeCase (fun _ => quick 20605800159083 (by decide)) (takeCase (fun _ => quick 2891559675200389 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 806312985088715 784774185872320 [47] := branch (takeCase (fun _ => quick 3950691292290497 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [43, 47] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 233252401135 226916659200 [47] := branch (takeCase (fun _ => quick 1849607213989 (by decide)) (takeCase (fun _ => quick 93107048509547 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 10029853248805 9762573542400 [47] := branch (takeCase (fun _ => quick 57197227885423 (by decide)) (takeCase (fun _ => quick 3338563113481409 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 431283689698615 419795819520000 [47] := branch (takeCase (fun _ => quick 2229994487145421 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [43, 47] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5364805226105 5219101000960 [47] := branch (takeCase (fun _ => quick 20623169831843 (by decide)) (takeCase (fun _ => quick 601390509932493 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 230686624722515 224539958973120 [47] := branch (takeCase (fun _ => quick 1824512375679593 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [43, 47] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 123390520200415 120039340861440 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [43, 47] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6_1 : certified 2837981964609545 2760904857652480 [47] := branch (takeCase (fun _ => quick 14175824619497075 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [43, 47] := branch (takeCase row_1_3_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [43, 47] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 43, 47] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 8377685485 8134807296 [47] := branch (takeCase (fun _ => quick 229666617559 (by decide)) (takeCase (fun _ => quick 6647043221465 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 26457978821572409 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 360240475855 349981595712 [47] := branch (takeCase (fun _ => quick 7981098278917 (by decide)) (takeCase (fun _ => quick 402983734432331 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 15490340461765 15049393497600 [47] := branch (takeCase (fun _ => quick 140630836318351 (by decide)) (takeCase (fun _ => quick 4325498157825953 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 666084639855895 647124105278784 [47] := branch (takeCase (fun _ => quick 23785005034922797 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [43, 47] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 192686766155 187439518112 [47] := branch (takeCase (fun _ => quick 3646598053697 (by decide)) (takeCase (fun _ => quick 324786641760271 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 8285530944665 8064159267864 [47] := branch (takeCase (fun _ => quick 20889402282179 (by decide)) (takeCase (fun _ => quick 13870969973950549 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 356277830620595 346763108507200 [47] := branch (takeCase (fun _ => quick 237220722594377 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [43, 47] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4431795621565 4311447866880 [47] := branch (takeCase (fun _ => quick 14982996132967 (by decide)) (takeCase (fun _ => quick 533397209364809 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 190567211727295 185490245727360 [47] := branch (takeCase (fun _ => quick 1295992304927413 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [43, 47] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 101931299295995 99163639888544 [47] := branch (takeCase (fun _ => quick 3061432099196465 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [43, 47] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5_1 : certified 2344419883807885 2280764056386816 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [43, 47] := branch (takeCase row_1_4_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [43, 47] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 43, 47] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 159176024215 154561397760 [47] := branch (takeCase (fun _ => quick 1234729272493 (by decide)) (takeCase (fun _ => quick 46836669990371 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6844569041245 6649652862720 [47] := branch (takeCase (fun _ => quick 15515178506887 (by decide)) (takeCase (fun _ => quick 2460447001830953 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 294316468773535 285938585856000 [47] := branch (takeCase (fun _ => quick 2296466124936469 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [43, 47] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3661048556945 3561352206720 [47] := branch (takeCase (fun _ => quick 12475044212699 (by decide)) (takeCase (fun _ => quick 1458843743442709 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 157425087948635 153219084711840 [47] := branch (takeCase (fun _ => quick 722306466254609 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [43, 47] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 84204116809735 81917540812800 [47] := branch (takeCase (fun _ => quick 417715701890269 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [43, 47] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4_1 : certified 1936694686623905 1884109878752640 [47] := branch (takeCase (fun _ => quick 15998030608547627 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [43, 47] := branch (takeCase row_1_5_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [43, 47] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 43, 47] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3024344460085 2936666616576 [47] := branch (takeCase (fun _ => quick 118318396579903 (by decide)) (takeCase (fun _ => quick 2951055660272369 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 130046811783655 126343406935872 [47] := branch (takeCase (fun _ => quick 539323420789309 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [43, 47] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 69559922581955 67665693290272 [47] := branch (takeCase (fun _ => quick 2680830609284633 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [43, 47] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_3_1 : certified 1599878219384965 1556433306785280 [47] := branch (takeCase (fun _ => quick 6788153680809295 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [43, 47] := branch (takeCase row_1_6_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [43, 47] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 43, 47] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 57462544741615 55796665774080 [47] := branch (takeCase (fun _ => quick 330333706452133 (by decide)) (takeCase (fun _ => quick 3575878092691307 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_2 : certified 2470889423889445 2400524734325760 [47] := branch (takeCase (fun _ => quick 361289124937327 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [43, 47] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2_1 : certified 1321638529057145 1285648173877760 [47] := branch (takeCase (fun _ => quick 8411032751465123 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [43, 47] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [43, 47] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 43, 47] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1091788350090685 1060136649766656 [47] := branch (takeCase (fun _ => quick 50076958368028519 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [43, 47] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [43, 47] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 43, 47] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [43, 47] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 43, 47] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [43, 47] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 43, 47] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 43, 47] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_49 : safe 746284565 742072320 1 49 48 :=
  scan_sound 746284565 742072320 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_145 : safe 746284565 742072320 1 145 48 :=
  scan_sound 746284565 742072320 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(12036362123,0),(65,0),(3,0),(5,0),(11,0),(3,0),(17779305743,0),(16483109233,0),(3,0),(9539839613,0),(1683153223,0),(3,0),(7,0),(5,0),(3,0),(11,0),(31121203819,1),(3,0),(5,0),(7,0),(3,0),(13,0),(14972449519,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(19335385823,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_241 : safe 746284565 742072320 1 241 48 :=
  scan_sound 746284565 742072320 1 241 [(30830080321,0),(3,0),(5,0),(13,0),(3,0),(31381581251,0),(11,0),(3,0),(215,0),(7,0),(3,0),(25954382087,0),(5,0),(3,0),(24792850613,0),(32728313023,0),(3,0),(5,0),(3994245037,0),(3,0),(235,0),(12505013923,0),(3,0),(7,0),(17,0),(3,0),(26478983453,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(42293209867,0),(3,0),(65,0),(15233506489,0),(3,0),(1459255301,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(39054454003,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_337 : safe 746284565 742072320 1 337 9 :=
  scan_sound 746284565 742072320 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(44066195555,0),(30940307173,0),(3,0),(27999813329,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 746284565 742072320 1 := block (n:=153) (join (join z_2_1_1_1_11_49 z_2_1_1_1_11_145) (join z_2_1_1_1_11_241 z_2_1_1_1_11_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_49 : safe 746284565 742072320 2 49 48 :=
  scan_sound 746284565 742072320 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_145 : safe 746284565 742072320 2 145 48 :=
  scan_sound 746284565 742072320 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(3409004040649,0),(3123892424185,0),(3,0),(5,0),(11,0),(3,0),(845,0),(4971585455281,0),(3,0),(95,0),(1469986601857,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(6832596533233,0),(3,0),(2639190103465,0),(2703331902745,0),(3,0),(3985129252897,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_241 : safe 746284565 742072320 2 241 48 :=
  scan_sound 746284565 742072320 2 241 [(8650767947089,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(9293016210481,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(4403616799057,0),(3,0),(5,0),(95,0),(3,0),(9987570443713,0),(4371438565657,0),(3,0),(7,0),(17,0),(3,0),(1062724764313,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(4005503743873,0),(3,0),(7068810890857,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(12600249508345,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_337 : safe 746284565 742072320 2 337 9 :=
  scan_sound 746284565 742072320 2 337 [(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 746284565 742072320 2 := block (n:=153) (join (join z_2_1_1_1_12_49 z_2_1_1_1_12_145) (join z_2_1_1_1_12_241 z_2_1_1_1_12_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_49 : safe 746284565 742072320 3 49 48 :=
  scan_sound 746284565 742072320 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_145 : safe 746284565 742072320 3 145 48 :=
  scan_sound 746284565 742072320 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(720643150612883,0),(65,0),(3,0),(5,0),(11,0),(3,0),(400948958565263,0),(680527822360561,0),(3,0),(257005581730949,0),(271108261071223,0),(3,0),(7,0),(5,0),(3,0),(11,0),(921717099377971,0),(3,0),(5,0),(7,0),(3,0),(13,0),(755386393397551,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_241 : safe 746284565 742072320 3 241 48 :=
  scan_sound 746284565 742072320 3 241 [(105698399795809,0),(3,0),(5,0),(13,0),(3,0),(124131828475451,0),(11,0),(3,0),(215,0),(7,0),(3,0),(2636097829342391,0),(5,0),(3,0),(1400818160453933,0),(784051128835999,0),(3,0),(5,0),(2174441200405909,0),(3,0),(3055,0),(1617895974307291,0),(3,0),(7,0),(17,0),(3,0),(1370427451810661,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(4336636487880841,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(4151935615689547,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_337 : safe 746284565 742072320 3 337 9 :=
  scan_sound 746284565 742072320 3 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(4382229746185499,0),(3213864976269373,0),(3,0),(1483072810282001,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 746284565 742072320 3 := block (n:=153) (join (join z_2_1_1_1_13_49 z_2_1_1_1_13_145) (join z_2_1_1_1_13_241 z_2_1_1_1_13_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_49 : safe 746284565 742072320 4 49 48 :=
  scan_sound 746284565 742072320 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_145 : safe 746284565 742072320 4 145 35 :=
  scan_sound 746284565 742072320 4 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(139176263043498913,0),(2856368366992897,0),(3,0),(5,0),(11,0),(3,0),(125215993788281137,0),(155381391581449009,0),(3,0),(199627349861314753,0),(110658050227339729,0),(3,0),(7,0),(5,0),(3,0),(11,0),(164908371873324577,0),(3,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 746284565 742072320 4 := block (n:=83) (join z_2_1_1_1_14_49 z_2_1_1_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_49 : safe 746284565 742072320 5 49 20 :=
  scan_sound 746284565 742072320 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 746284565 742072320 5 := block (n:=20) z_2_1_1_1_15_49 (by decide)
private lemma b_2_1_1_1_16 : barrier 746284565 742072320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 746284565 742072320 [] := by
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
private lemma z_2_1_1_1_21_49 : safe 35075374555 34892858880 1 49 48 :=
  scan_sound 35075374555 34892858880 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_145 : safe 35075374555 34892858880 1 145 48 :=
  scan_sound 35075374555 34892858880 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(2839409759,0),(3,0),(476332759315,0),(411438600809,0),(3,0),(7,0),(5,0),(3,0),(11,0),(651835876997,0),(3,0),(5,0),(7,0),(3,0),(13,0),(385183582529,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1363377200209,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_241 : safe 35075374555 34892858880 1 241 48 :=
  scan_sound 35075374555 34892858880 1 241 [(1471075024271,0),(3,0),(5,0),(13,0),(3,0),(233226842797,0),(11,0),(3,0),(215,0),(7,0),(3,0),(782356987561,0),(5,0),(3,0),(625283325019,0),(1663437269105,0),(3,0),(5,0),(1020043651811,0),(3,0),(235,0),(1576134526925,0),(3,0),(7,0),(17,0),(3,0),(603932912755,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(755243472869,0),(3,0),(65,0),(1038771043223,0),(3,0),(879575817739,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1273273668221,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_337 : safe 35075374555 34892858880 1 337 24 :=
  scan_sound 35075374555 34892858880 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(633994738189,0),(1552332841259,0),(3,0),(2250748085503,0),(5,0),(3,0),(921648252169,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(1271531829827,0),(3,0),(13,0),(95,0),(3,0),(1920410517985,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 35075374555 34892858880 1 := block (n:=168) (join (join z_2_1_1_1_21_49 z_2_1_1_1_21_145) (join z_2_1_1_1_21_241 z_2_1_1_1_21_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_49 : safe 35075374555 34892858880 2 49 48 :=
  scan_sound 35075374555 34892858880 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_145 : safe 35075374555 34892858880 2 145 48 :=
  scan_sound 35075374555 34892858880 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(219144994571039,0),(3,0),(95,0),(181345585496399,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(9760900027871,0),(3,0),(9307306040231,0),(174491274705719,0),(3,0),(195738346416815,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_241 : safe 35075374555 34892858880 2 241 48 :=
  scan_sound 35075374555 34892858880 2 241 [(171937669155455,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(84757206374303,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(509694625696895,0),(3,0),(5,0),(95,0),(3,0),(210593326966031,0),(275834185989431,0),(3,0),(7,0),(17,0),(3,0),(514335829350839,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(309986215248719,0),(3,0),(289546491490535,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(535893159336023,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_337 : safe 35075374555 34892858880 2 337 24 :=
  scan_sound 35075374555 34892858880 2 337 [(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(754620337464335,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(100110001922423,0),(3,0),(194034326677151,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 35075374555 34892858880 2 := block (n:=168) (join (join z_2_1_1_1_22_49 z_2_1_1_1_22_145) (join z_2_1_1_1_22_241 z_2_1_1_1_22_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_49 : safe 35075374555 34892858880 3 49 48 :=
  scan_sound 35075374555 34892858880 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_145 : safe 35075374555 34892858880 3 145 48 :=
  scan_sound 35075374555 34892858880 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7284871327248863,0),(3,0),(30580360008891787,0),(4302915574583609,0),(3,0),(7,0),(5,0),(3,0),(11,0),(48014949657175613,0),(3,0),(5,0),(7,0),(3,0),(13,0),(63647755220338433,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_241 : safe 35075374555 34892858880 3 241 36 :=
  scan_sound 35075374555 34892858880 3 241 [(14063017055447663,0),(3,0),(5,0),(13,0),(3,0),(65853785123654581,0),(11,0),(3,0),(215,0),(7,0),(3,0),(88773595289653753,0),(5,0),(3,0),(86513884632582499,0),(107708718756776849,0),(3,0),(5,0),(91177256885014907,0),(3,0),(3055,0),(119805429527117333,0),(3,0),(7,0),(17,0),(3,0),(119373715998549163,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 35075374555 34892858880 3 := block (n:=132) (join z_2_1_1_1_23_49 (join z_2_1_1_1_23_145 z_2_1_1_1_23_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_49 : safe 35075374555 34892858880 4 49 25 :=
  scan_sound 35075374555 34892858880 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 35075374555 34892858880 4 := block (n:=25) z_2_1_1_1_24_49 (by decide)
private lemma b_2_1_1_1_25 : barrier 35075374555 34892858880 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 35075374555 34892858880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 35075374555 34892858880 [] := by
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

private lemma row_2_1_1_1 : certified 15878395 15459840 [47] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5626363303487 (by decide)) (takeCase (fun _ => quick 405792160324849 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_49 : safe 32090236295 31925975040 1 49 48 :=
  scan_sound 32090236295 31925975040 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_145 : safe 32090236295 31925975040 1 145 48 :=
  scan_sound 32090236295 31925975040 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(842120161271,0),(297621125461,0),(3,0),(7,0),(5,0),(3,0),(11,0),(880963659457,0),(3,0),(5,0),(7,0),(3,0),(13,0),(957367333453,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(519247637021,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_241 : safe 32090236295 31925975040 1 241 48 :=
  scan_sound 32090236295 31925975040 1 241 [(268114973251,0),(3,0),(5,0),(13,0),(3,0),(349115344073,0),(11,0),(3,0),(215,0),(7,0),(3,0),(52334659733,0),(5,0),(3,0),(934175724191,0),(1439227996093,0),(3,0),(5,0),(1620585866119,0),(3,0),(235,0),(36091332457,0),(3,0),(7,0),(17,0),(3,0),(1415717896151,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(14634242209,0),(3,0),(65,0),(757688332459,0),(3,0),(443330211983,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(685504002649,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_337 : safe 32090236295 31925975040 1 337 27 :=
  scan_sound 32090236295 31925975040 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(229565498537,0),(230079505711,0),(3,0),(1296097161971,0),(5,0),(3,0),(1461935999861,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(2165481779047,0),(3,0),(13,0),(95,0),(3,0),(355230470765,0),(5,0),(3,0),(65,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 32090236295 31925975040 1 := block (n:=171) (join (join z_2_1_1_2_11_49 z_2_1_1_2_11_145) (join z_2_1_1_2_11_241 z_2_1_1_2_11_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_49 : safe 32090236295 31925975040 2 49 48 :=
  scan_sound 32090236295 31925975040 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_145 : safe 32090236295 31925975040 2 145 48 :=
  scan_sound 32090236295 31925975040 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(95,0),(48124143446275,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(240941122704979,0),(3,0),(137171054861179,0),(185959538655691,0),(3,0),(83613085222627,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_241 : safe 32090236295 31925975040 2 241 48 :=
  scan_sound 32090236295 31925975040 2 241 [(3490634829427,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(371528719461139,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(29395444523635,0),(3,0),(5,0),(95,0),(3,0),(360180108197827,0),(215905659465163,0),(3,0),(7,0),(17,0),(3,0),(207109830472267,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(197475082343683,0),(3,0),(587210277936571,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(311125771206763,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_337 : safe 32090236295 31925975040 2 337 27 :=
  scan_sound 32090236295 31925975040 2 337 [(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(36567210675907,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(471542016621835,0),(3,0),(869636662805011,0),(5,0),(3,0),(231358982537995,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 32090236295 31925975040 2 := block (n:=171) (join (join z_2_1_1_2_12_49 z_2_1_1_2_12_145) (join z_2_1_1_2_12_241 z_2_1_1_2_12_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_49 : safe 32090236295 31925975040 3 49 48 :=
  scan_sound 32090236295 31925975040 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_145 : safe 32090236295 31925975040 3 145 48 :=
  scan_sound 32090236295 31925975040 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(83736406189583,0),(44970495911193061,0),(3,0),(7,0),(5,0),(3,0),(11,0),(35184448284365593,0),(3,0),(5,0),(7,0),(3,0),(13,0),(37580432249197837,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_241 : safe 32090236295 31925975040 3 241 40 :=
  scan_sound 32090236295 31925975040 3 241 [(18286622819990947,0),(3,0),(5,0),(13,0),(3,0),(27074215880333873,0),(11,0),(3,0),(215,0),(7,0),(3,0),(98485770694284197,0),(5,0),(3,0),(5598988064118791,0),(112599218792181853,0),(3,0),(5,0),(70941845922146623,0),(3,0),(3055,0),(19905067356965137,0),(3,0),(7,0),(17,0),(3,0),(113996755268465327,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(100493636698915867,0),(3,0),(65,0),(11,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 32090236295 31925975040 3 := block (n:=136) (join z_2_1_1_2_13_49 (join z_2_1_1_2_13_145 z_2_1_1_2_13_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_49 : safe 32090236295 31925975040 4 49 26 :=
  scan_sound 32090236295 31925975040 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 32090236295 31925975040 4 := block (n:=26) z_2_1_1_2_14_49 (by decide)
private lemma b_2_1_1_2_15 : barrier 32090236295 31925975040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 32090236295 31925975040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 32090236295 31925975040 [] := by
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

private lemma row_2_1_1_2 : certified 682770985 665124480 [47] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 187809841373 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 141928626724541 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 29359152355 28600704000 [47] := branch (takeCase (fun _ => quick 8733644473 (by decide)) (takeCase (fun _ => quick 4575446526359 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1262443551265 1229830623360 [47] := branch (takeCase (fun _ => quick 2855070006955 (by decide)) (takeCase (fun _ => quick 219504395952197 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_5 : certified 54285072704395 52882717155840 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6 : certified 2334258126288985 2273956838052480 [47] := branch (takeCase (fun _ => quick 5075980302852355 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [43, 47] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_49 : safe 17164544995 17098583040 1 49 48 :=
  scan_sound 17164544995 17098583040 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_145 : safe 17164544995 17098583040 1 145 48 :=
  scan_sound 17164544995 17098583040 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_241 : safe 17164544995 17098583040 1 241 48 :=
  scan_sound 17164544995 17098583040 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(692623703185,0),(5,0),(3,0),(223941626131,0),(333587446169,0),(3,0),(5,0),(859516531931,0),(3,0),(235,0),(204114567509,0),(3,0),(7,0),(17,0),(3,0),(40121349355,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(966338191661,0),(3,0),(65,0),(614932585391,0),(3,0),(816584977987,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(941109954437,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_337 : safe 17164544995 17098583040 1 337 48 :=
  scan_sound 17164544995 17098583040 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(118966537621,0),(823432305251,0),(3,0),(1132513087831,0),(5,0),(3,0),(1229150757361,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(1028514899771,0),(3,0),(13,0),(95,0),(3,0),(824906912905,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(568599654803,0),(3,0),(40930696711,0),(13,0),(3,0),(11,0),(551549133071,0),(3,0),(7,0),(5,0),(3,0),(682438170781,0),(1204354184555,0),(3,0),(5,0),(7,0),(3,0),(892994975545,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_433 : safe 17164544995 17098583040 1 433 44 :=
  scan_sound 17164544995 17098583040 1 433 [(437135990567,0),(3,0),(19,0),(1179962557121,0),(3,0),(1277504087029,0),(5,0),(3,0),(1359779719351,0),(11,0),(3,0),(5,0),(467906890943,0),(3,0),(947399340499,0),(156845942873,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(339512761321,0),(13,0),(3,0),(5,0),(854462762609,0),(3,0),(189300340261,0),(17,0),(3,0),(7,0),(1318102571501,0),(3,0),(1568443719937,0),(5,0),(3,0),(91946583811,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 17164544995 17098583040 1 := block (n:=236) (join (join z_2_1_2_1_11_49 z_2_1_2_1_11_145) (join z_2_1_2_1_11_241 (join z_2_1_2_1_11_337 z_2_1_2_1_11_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_49 : safe 17164544995 17098583040 2 49 48 :=
  scan_sound 17164544995 17098583040 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_145 : safe 17164544995 17098583040 2 145 48 :=
  scan_sound 17164544995 17098583040 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_241 : safe 17164544995 17098583040 2 241 48 :=
  scan_sound 17164544995 17098583040 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(174320994808535,0),(3,0),(5,0),(95,0),(3,0),(35397077148647,0),(165914314392143,0),(3,0),(7,0),(17,0),(3,0),(220909418025167,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(138720605573159,0),(3,0),(215293521184127,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(211835411502191,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_337 : safe 17164544995 17098583040 2 337 48 :=
  scan_sound 17164544995 17098583040 2 337 [(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(162947347670759,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(217583360157839,0),(3,0),(89512503859703,0),(5,0),(3,0),(804000877199,0),(17,0),(3,0),(5,0),(65966749169567,0),(3,0),(252391783174679,0),(13,0),(3,0),(11,0),(71072131509479,0),(3,0),(7,0),(5,0),(3,0),(65,0),(207890454996431,0),(3,0),(5,0),(7,0),(3,0),(419336783445911,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_433 : safe 17164544995 17098583040 2 433 44 :=
  scan_sound 17164544995 17098583040 2 433 [(79041077467223,0),(3,0),(19,0),(236345643507527,0),(3,0),(154846655957519,0),(5,0),(3,0),(426598021558391,0),(11,0),(3,0),(5,0),(179227735239239,0),(3,0),(445690946269727,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(215,0),(13,0),(3,0),(5,0),(379205562358247,0),(3,0),(659813204717615,0),(17,0),(3,0),(7,0),(462670109201567,0),(3,0),(65,0),(5,0),(3,0),(215,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 17164544995 17098583040 2 := block (n:=236) (join (join z_2_1_2_1_12_49 z_2_1_2_1_12_145) (join z_2_1_2_1_12_241 (join z_2_1_2_1_12_337 z_2_1_2_1_12_433))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_49 : safe 17164544995 17098583040 3 49 48 :=
  scan_sound 17164544995 17098583040 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_145 : safe 17164544995 17098583040 3 145 48 :=
  scan_sound 17164544995 17098583040 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_241 : safe 17164544995 17098583040 3 241 48 :=
  scan_sound 17164544995 17098583040 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(53660281593338977,0),(5,0),(3,0),(33055307748284251,0),(49043944743913913,0),(3,0),(5,0),(72879725630189363,0),(3,0),(3055,0),(39062934119702237,0),(3,0),(7,0),(17,0),(3,0),(65288256631835107,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(31668112083474527,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(26723214678762221,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_337 : safe 17164544995 17098583040 3 337 19 :=
  scan_sound 17164544995 17098583040 3 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(53513639752110493,0),(16312585839579851,0),(3,0),(136528349736748567,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(72459056986639187,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 17164544995 17098583040 3 := block (n:=163) (join (join z_2_1_2_1_13_49 z_2_1_2_1_13_145) (join z_2_1_2_1_13_241 z_2_1_2_1_13_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_49 : safe 17164544995 17098583040 4 49 33 :=
  scan_sound 17164544995 17098583040 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 17164544995 17098583040 4 := block (n:=33) z_2_1_2_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_15_49 : safe 17164544995 17098583040 5 49 2 :=
  scan_sound 17164544995 17098583040 5 49 [(7,0),(3,0)] (by decide)
private lemma b_2_1_2_1_15 : barrier 17164544995 17098583040 5 := block (n:=2) z_2_1_2_1_15_49 (by decide)
private lemma b_2_1_2_1_16 : barrier 17164544995 17098583040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 17164544995 17098583040 [] := by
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

private lemma row_2_1_2_1 : certified 365203085 356220480 [47] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 61121254969 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 258431572876249 (by decide)) (takeCase (fun _ => quick 11500078335146039 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_2_2 : certified 15703732655 15325576560 [47] := branch (takeCase (fun _ => quick 62703714917 (by decide)) (takeCase (fun _ => quick 951845944411 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 7390615846917355 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_3 : certified 675260504165 659007888000 [47] := branch (takeCase (fun _ => quick 3872168939951 (by decide)) (takeCase (fun _ => quick 271924542517633 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 29036201679095 28337347279920 [47] := branch (takeCase (fun _ => quick 208660630483085 (by decide)) (takeCase (fun _ => quick 2890869723369619 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 1248556672201085 1218505941132480 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [43, 47] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8399670955 8193715200 [47] := branch (takeCase (fun _ => quick 19163937313 (by decide)) (takeCase (fun _ => quick 643143683759 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 4919636748881231 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 361185851065 352515974400 [47] := branch (takeCase (fun _ => quick 2845040282851 (by decide)) (takeCase (fun _ => quick 140973918317453 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 15530991595795 15158373120000 [47] := branch (takeCase (fun _ => quick 120969770410537 (by decide)) (takeCase (fun _ => quick 1693022694501671 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 667832638619185 651810230380800 [47] := branch (takeCase (fun _ => quick 1609734187256059 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [43, 47] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 193192431965 188456093760 [47] := branch (takeCase (fun _ => quick 1056078336647 (by decide)) (takeCase (fun _ => quick 35372823237097 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 8307274574495 8107895124720 [47] := branch (takeCase (fun _ => quick 73282902059285 (by decide)) (takeCase (fun _ => quick 818421019077307 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 357212806703285 348643773456000 [47] := branch (takeCase (fun _ => quick 280872353296319 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [43, 47] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4443425935195 4334490800640 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 191067315213385 186481615582080 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [43, 47] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 102198796509485 99693289058880 [47] := branch (takeCase (fun _ => quick 593164184915735 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [43, 47] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7_1 : certified 2350572319718155 2292945648998400 [47] := branch (takeCase (fun _ => quick 11915951663830273 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [43, 47] := branch (takeCase row_2_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [43, 47] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 43, 47] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_49 : safe 14179406735 14136477696 1 49 48 :=
  scan_sound 14179406735 14136477696 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_145 : safe 14179406735 14136477696 1 145 48 :=
  scan_sound 14179406735 14136477696 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_241 : safe 14179406735 14136477696 1 241 48 :=
  scan_sound 14179406735 14136477696 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(2858627742625,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_337 : safe 14179406735 14136477696 1 337 48 :=
  scan_sound 14179406735 14136477696 1 337 [(169,0),(3,0),(11,0),(7,0),(3,0),(3438285963377,0),(578081932327,0),(3,0),(4926287399435,0),(5,0),(3,0),(168756902813,0),(19,0),(3,0),(5,0),(23,0),(3,0),(7,0),(1157888609311,0),(3,0),(13,0),(95,0),(3,0),(4559018894933,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(88936287127,0),(3,0),(2394445443323,0),(13,0),(3,0),(11,0),(81557144419,0),(3,0),(7,0),(5,0),(3,0),(189126202073,0),(5006986983055,0),(3,0),(5,0),(7,0),(3,0),(5269843749701,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_433 : safe 14179406735 14136477696 1 433 48 :=
  scan_sound 14179406735 14136477696 1 433 [(2665350632347,0),(3,0),(19,0),(474445665325,0),(3,0),(3273332717393,0),(5,0),(3,0),(308912926187,0),(11,0),(3,0),(5,0),(4755598671187,0),(3,0),(3913309159127,0),(1457664153061,0),(3,0),(13,0),(7,0),(3,0),(11,0),(5,0),(3,0),(916941851189,0),(13,0),(3,0),(5,0),(4517798563357,0),(3,0),(4338765174209,0),(17,0),(3,0),(7,0),(764379210217,0),(3,0),(308631377261,0),(5,0),(3,0),(62867917895,0),(7,0),(3,0),(5,0),(11,0),(3,0),(2398578527891,0),(4966353582433,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_529 : safe 14179406735 14136477696 1 529 48 :=
  scan_sound 14179406735 14136477696 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(589071234535,0),(3,0),(5,0),(2068671441241,0),(3,0),(19,0),(7,0),(3,0),(2027928004535,0),(13,0),(3,0),(47,0),(5,0),(3,0),(95,0),(13,0),(3,0),(5,0),(1278300944491,0),(3,0),(7,0),(11,0),(3,0),(3199747922081,0),(19,0),(3,0),(2469512280251,0),(5,0),(3,0),(1094612509517,0),(43,0),(3,0),(5,0),(19,0),(3,0),(13,0),(4877560581199,0),(3,0),(3814686831731,0),(333831689281,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_625 : safe 14179406735 14136477696 1 625 18 :=
  scan_sound 14179406735 14136477696 1 625 [(5,0),(3,0),(17,0),(1862825523181,0),(3,0),(5,0),(7,0),(3,0),(2137312611755,0),(23,0),(3,0),(8801008994621,0),(11,0),(3,0),(737816565911,0),(5,0),(3,0),(1124946810377,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 14179406735 14136477696 1 := block (n:=306) (join (join z_2_2_1_1_11_49 (join z_2_2_1_1_11_145 z_2_2_1_1_11_241)) (join (join z_2_2_1_1_11_337 z_2_2_1_1_11_433) (join z_2_2_1_1_11_529 z_2_2_1_1_11_625))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_49 : safe 14179406735 14136477696 2 49 48 :=
  scan_sound 14179406735 14136477696 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_145 : safe 14179406735 14136477696 2 145 48 :=
  scan_sound 14179406735 14136477696 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_241 : safe 14179406735 14136477696 2 241 48 :=
  scan_sound 14179406735 14136477696 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(828380988663619,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_337 : safe 14179406735 14136477696 2 337 48 :=
  scan_sound 14179406735 14136477696 2 337 [(43,0),(3,0),(11,0),(7,0),(3,0),(13,0),(19,0),(3,0),(19,0),(5,0),(3,0),(1329239291974747,0),(19,0),(3,0),(5,0),(13,0),(3,0),(7,0),(13,0),(3,0),(13,0),(1534300338127075,0),(3,0),(990418956575275,0),(5,0),(3,0),(495241309277923,0),(17,0),(3,0),(5,0),(2048978547515059,0),(3,0),(702070904189899,0),(13,0),(3,0),(11,0),(1190866101594715,0),(3,0),(7,0),(5,0),(3,0),(13,0),(1840314341361955,0),(3,0),(5,0),(7,0),(3,0),(1200764380119883,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_433 : safe 14179406735 14136477696 2 433 48 :=
  scan_sound 14179406735 14136477696 2 433 [(610003983020299,0),(3,0),(19,0),(529779654474043,0),(3,0),(2102664464831587,0),(5,0),(3,0),(646747628061355,0),(11,0),(3,0),(5,0),(1795034174465083,0),(3,0),(1958632376618803,0),(19,0),(3,0),(19,0),(7,0),(3,0),(11,0),(5,0),(3,0),(43,0),(13,0),(3,0),(5,0),(2962093982777179,0),(3,0),(2517696137771011,0),(17,0),(3,0),(7,0),(1283449990483891,0),(3,0),(13,0),(5,0),(3,0),(43,0),(7,0),(3,0),(5,0),(11,0),(3,0),(2582490917196475,0),(13,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_529 : safe 14179406735 14136477696 2 529 48 :=
  scan_sound 14179406735 14136477696 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(3931793427228883,0),(3,0),(5,0),(2553681566922835,0),(3,0),(19,0),(7,0),(3,0),(4116244105432051,0),(13,0),(3,0),(1026340149100339,0),(5,0),(3,0),(262106667808411,0),(2694071313959779,0),(3,0),(5,0),(19,0),(3,0),(7,0),(11,0),(3,0),(567936347270467,0),(19,0),(3,0),(573416149492555,0),(5,0),(3,0),(3775615832686843,0),(13,0),(3,0),(5,0),(13,0),(3,0),(13,0),(4691672332592803,0),(3,0),(3813732854828155,0),(19,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_625 : safe 14179406735 14136477696 2 625 18 :=
  scan_sound 14179406735 14136477696 2 625 [(5,0),(3,0),(17,0),(3297234014127547,0),(3,0),(5,0),(7,0),(3,0),(1375387672607275,0),(1916799882309523,0),(3,0),(1435600858041115,0),(11,0),(3,0),(61009,0),(5,0),(3,0),(13,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 14179406735 14136477696 2 := block (n:=306) (join (join z_2_2_1_1_12_49 (join z_2_2_1_1_12_145 z_2_2_1_1_12_241)) (join (join z_2_2_1_1_12_337 z_2_2_1_1_12_433) (join z_2_2_1_1_12_529 z_2_2_1_1_12_625))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_49 : safe 14179406735 14136477696 3 49 48 :=
  scan_sound 14179406735 14136477696 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_145 : safe 14179406735 14136477696 3 145 48 :=
  scan_sound 14179406735 14136477696 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_241 : safe 14179406735 14136477696 3 241 48 :=
  scan_sound 14179406735 14136477696 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(438492651498022633,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_337 : safe 14179406735 14136477696 3 337 28 :=
  scan_sound 14179406735 14136477696 3 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(76134733326067673,0),(112190571934836847,0),(3,0),(5711793114935243,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(59400451576396375,0),(3,0),(13,0),(95,0),(3,0),(67375995392124245,0),(5,0),(3,0),(65,0),(17,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 14179406735 14136477696 3 := block (n:=172) (join (join z_2_2_1_1_13_49 z_2_2_1_1_13_145) (join z_2_2_1_1_13_241 z_2_2_1_1_13_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_49 : safe 14179406735 14136477696 4 49 35 :=
  scan_sound 14179406735 14136477696 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 14179406735 14136477696 4 := block (n:=35) z_2_2_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_15_49 : safe 14179406735 14136477696 5 49 3 :=
  scan_sound 14179406735 14136477696 5 49 [(7,0),(3,0),(0,0)] (by decide)
private lemma b_2_2_1_1_15 : barrier 14179406735 14136477696 5 := block (n:=3) z_2_2_1_1_15_49 (by decide)
private lemma b_2_2_1_1_16 : barrier 14179406735 14136477696 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 14179406735 14136477696 [] := by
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

private lemma row_2_2_1_1 : certified 301689505 294509952 [47] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 68785566533 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1077374670610853 (by decide)) (takeCase (fun _ => quick 53256218406106987 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_2 : certified 12972648715 12670621344 [47] := branch (takeCase (fun _ => quick 575461990657 (by decide)) (takeCase (fun _ => quick 25609055688527 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 41075390625203375 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 557823894745 544843411200 [47] := branch (takeCase (fun _ => quick 4467949842307 (by decide)) (takeCase (fun _ => quick 23683304743661 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 23986427474035 23428273375008 [47] := branch (takeCase (fun _ => quick 388207138061833 (by decide)) (takeCase (fun _ => quick 8126904161634407 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 1031416381383505 1007415761818752 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [43, 47] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6938858615 6786000144 [47] := branch (takeCase (fun _ => quick 43796083469 (by decide)) (takeCase (fun _ => quick 13753555229779 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3177739634225683 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 298370920445 291952233468 [47] := branch (takeCase (fun _ => quick 4411258657895 (by decide)) (takeCase (fun _ => quick 110737541301913 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 12829949579135 12554100266400 [47] := branch (takeCase (fun _ => quick 33434444540789 (by decide)) (takeCase (fun _ => quick 1431237741090907 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 551687831902805 539826465682476 [47] := branch (takeCase (fun _ => quick 17954787011824031 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [43, 47] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 159593748145 156090274560 [47] := branch (takeCase (fun _ => quick 245681589115 (by decide)) (takeCase (fun _ => quick 61976387337845 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6862531170235 6715429312320 [47] := branch (takeCase (fun _ => quick 11664766033393 (by decide)) (takeCase (fun _ => quick 581947246432991 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 295088840320105 288767007936000 [47] := branch (takeCase (fun _ => quick 2510083296343123 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [43, 47] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3670656207335 3590088586128 [47] := branch (takeCase (fun _ => quick 160572564993341 (by decide)) (takeCase (fun _ => quick 1307000518635187 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 157838216915405 154455402125916 [47] := branch (takeCase (fun _ => quick 6130353243612599 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [43, 47] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 84425092768705 82572049752192 [47] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [43, 47] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6_1 : certified 1941777133680215 1899157156571664 [47] := branch (takeCase (fun _ => quick 78371255113137773 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [43, 47] := branch (takeCase row_2_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [43, 47] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 43, 47] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5732100595 5596462080 [47] := branch (takeCase (fun _ => quick 37247030665 (by decide)) (takeCase (fun _ => quick 1375736056775 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 173945248246631 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 246480325585 240775061760 [47] := branch (takeCase (fun _ => quick 2061367595803 (by decide)) (takeCase (fun _ => quick 16975980887765 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 10598654000155 10353454848000 [47] := branch (takeCase (fun _ => quick 67390571638993 (by decide)) (takeCase (fun _ => quick 3299163411429119 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 455742122006665 445198685656320 [47] := branch (takeCase (fun _ => quick 1966930191775987 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [43, 47] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 131838313685 128951813760 [47] := branch (takeCase (fun _ => quick 476880728927 (by decide)) (takeCase (fun _ => quick 28599037874641 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5669047488455 5547858714720 [47] := branch (takeCase (fun _ => quick 33438017579933 (by decide)) (takeCase (fun _ => quick 1708011848841427 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 243769042003565 238560855456000 [47] := branch (takeCase (fun _ => quick 1095174496296791 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [43, 47] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 3032281214755 2966124902400 [47] := branch (takeCase (fun _ => quick 13021169361913 (by decide)) (takeCase (fun _ => quick 1164285432323159 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 130388092234465 127610782732800 [47] := branch (takeCase (fun _ => quick 1090427088787051 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [43, 47] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 69742467939365 68221105941120 [47] := branch (takeCase (fun _ => quick 214388071898735 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [43, 47] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_5_1 : certified 1604076762605395 1569085669831680 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [43, 47] := branch (takeCase row_2_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [43, 47] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 43, 47] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 108909911305 106333552512 [47] := branch (takeCase (fun _ => quick 82029973363 (by decide)) (takeCase (fun _ => quick 24420001324157 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4683126186115 4574759429664 [47] := branch (takeCase (fun _ => quick 14367053562841 (by decide)) (takeCase (fun _ => quick 5165403748695383 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 201374426002945 196717072147200 [47] := branch (takeCase (fun _ => quick 1686559453700107 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [43, 47] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2504927960015 2450102272464 [47] := branch (takeCase (fun _ => quick 75075054594053 (by decide)) (takeCase (fun _ => quick 2340141765900619 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 107711902280645 105410081858508 [47] := branch (takeCase (fun _ => quick 4984725601829711 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [43, 47] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 57613343080345 56356782831360 [47] := branch (takeCase (fun _ => quick 448709253875011 (by decide)) (takeCase (fun _ => quick 15557064400039469 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_2 : certified 2477373752454835 2424622497721920 [47] := branch (takeCase (fun _ => quick 3768729543337801 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [43, 47] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4_1 : certified 1325106890847935 1296210435685968 [47] := branch (takeCase (fun _ => quick 1438534979465141 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [43, 47] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [43, 47] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 43, 47] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2069288314795 2020338270720 [47] := branch (takeCase (fun _ => quick 9446113586977 (by decide)) (takeCase (fun _ => quick 395766020178863 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 88979397536185 86920462419840 [47] := branch (takeCase (fun _ => quick 95545472812003 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [43, 47] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 47593631240285 46551960987840 [47] := branch (takeCase (fun _ => quick 97703164445063 (by decide)) (takeCase (fun _ => quick 20781289428096553 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_2 : certified 2046526143332255 2002792321590480 [47] := branch (takeCase (fun _ => quick 13075480038719765 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [43, 47] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 1094653518526555 1070779283481600 [47] := branch (takeCase (fun _ => quick 1401865274878993 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [43, 47] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [43, 47] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 43, 47] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 39316477981105 38386427916672 [47] := branch (takeCase (fun _ => quick 995821398291067 (by decide)) (takeCase (fun _ => quick 65560704595735157 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2 : certified 1690608553187515 1651488819233184 [47] := branch (takeCase (fun _ => quick 50290064261193457 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [43, 47] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 904278993565415 884487276579984 [47] := branch (takeCase (fun _ => quick 16445984128841021 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [43, 47] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [43, 47] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 43, 47] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 747013081640995 729342131189760 [47] := branch (takeCase (fun _ => quick 5829244565893369 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [43, 47] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [43, 47] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 43, 47] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [43, 47] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 43, 47] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [43, 47] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 43, 47] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10_1 : certified 119157272720362435 113694492684660768 [43, 47] := branch (capEnd (by decide))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 43, 47] := branch (takeCase row_2_10_1 (capEnd (by decide)))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 43, 47] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_49 : safe 9701699345 9650995200 1 49 48 :=
  scan_sound 9701699345 9650995200 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_145 : safe 9701699345 9650995200 1 145 48 :=
  scan_sound 9701699345 9650995200 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(252054453899,0),(112528372213,0),(3,0),(116808168497,0),(188458007971,0),(3,0),(7,0),(5,0),(3,0),(11,0),(350268708439,0),(3,0),(5,0),(7,0),(3,0),(13,0),(55791207403,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(73894131611,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_241 : safe 9701699345 9650995200 1 241 48 :=
  scan_sound 9701699345 9650995200 1 241 [(172834321669,0),(3,0),(5,0),(13,0),(3,0),(288789127439,0),(11,0),(3,0),(215,0),(7,0),(3,0),(202778614883,0),(5,0),(3,0),(327198708041,0),(96507650299,0),(3,0),(5,0),(39173123617,0),(3,0),(235,0),(131592355183,0),(3,0),(7,0),(17,0),(3,0),(395695262033,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(183121672567,0),(3,0),(65,0),(39860009053,0),(3,0),(300268806617,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(318218543359,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_337 : safe 9701699345 9650995200 1 337 23 :=
  scan_sound 9701699345 9650995200 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(206357061167,0),(74827992121,0),(3,0),(405635302613,0),(5,0),(3,0),(585348595331,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(219140603713,0),(3,0),(13,0),(95,0),(3,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 9701699345 9650995200 1 := block (n:=167) (join (join z_3_1_1_1_11_49 z_3_1_1_1_11_145) (join z_3_1_1_1_11_241 z_3_1_1_1_11_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_49 : safe 9701699345 9650995200 2 49 48 :=
  scan_sound 9701699345 9650995200 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_145 : safe 9701699345 9650995200 2 145 48 :=
  scan_sound 9701699345 9650995200 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17336320690741,0),(3,0),(95,0),(69376209418309,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(53347368231541,0),(3,0),(28933521139981,0),(91716768557629,0),(3,0),(6187620765541,0),(5,0),(3,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_241 : safe 9701699345 9650995200 2 241 48 :=
  scan_sound 9701699345 9650995200 2 241 [(33619282163029,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(120249527320501,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(63776461457749,0),(3,0),(5,0),(95,0),(3,0),(74655213263749,0),(30340568010301,0),(3,0),(7,0),(17,0),(3,0),(105843070442941,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(1595711276101,0),(3,0),(110542344139981,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(160624795402909,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_337 : safe 9701699345 9650995200 2 337 23 :=
  scan_sound 9701699345 9650995200 2 337 [(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(150474216201349,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(98278817350909,0),(3,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 9701699345 9650995200 2 := block (n:=167) (join (join z_3_1_1_1_12_49 z_3_1_1_1_12_145) (join z_3_1_1_1_12_241 z_3_1_1_1_12_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_49 : safe 9701699345 9650995200 3 49 48 :=
  scan_sound 9701699345 9650995200 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_145 : safe 9701699345 9650995200 3 145 48 :=
  scan_sound 9701699345 9650995200 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(10632353282798197,0),(3,0),(2411934840029273,0),(14952051219188371,0),(3,0),(7,0),(5,0),(3,0),(11,0),(11216336726719039,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2207560785126187,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_241 : safe 9701699345 9650995200 3 241 48 :=
  scan_sound 9701699345 9650995200 3 241 [(20201732727929509,0),(3,0),(5,0),(13,0),(3,0),(2255910443935079,0),(11,0),(3,0),(215,0),(7,0),(3,0),(2355882168388307,0),(5,0),(3,0),(23907340932875681,0),(38050123079993179,0),(3,0),(5,0),(13897794777356713,0),(3,0),(3055,0),(15493501837196167,0),(3,0),(7,0),(17,0),(3,0),(24880126475469497,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(8643423146850157,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(30318690383151799,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_337 : safe 9701699345 9650995200 3 337 23 :=
  scan_sound 9701699345 9650995200 3 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(9682531988756423,0),(14988973318702321,0),(3,0),(34760926001190677,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(79957977554633737,0),(3,0),(13,0),(95,0),(3,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 9701699345 9650995200 3 := block (n:=167) (join (join z_3_1_1_1_13_49 z_3_1_1_1_13_145) (join z_3_1_1_1_13_241 z_3_1_1_1_13_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_49 : safe 9701699345 9650995200 4 49 40 :=
  scan_sound 9701699345 9650995200 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 9701699345 9650995200 4 := block (n:=40) z_3_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_15_49 : safe 9701699345 9650995200 5 49 5 :=
  scan_sound 9701699345 9650995200 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_15 : barrier 9701699345 9650995200 5 := block (n:=5) z_3_1_1_1_15_49 (by decide)
private lemma b_3_1_1_1_16 : barrier 9701699345 9650995200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 9701699345 9650995200 [] := by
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

private lemma row_3_1_1_1 : certified 206419135 201062400 [47] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 329817947 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 109276605002363 (by decide)) (takeCase (fun _ => quick 6622152222430069 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 8876022805 8650252800 [47] := branch (takeCase (fun _ => quick 48143551903 (by decide)) (takeCase (fun _ => quick 1990913761169 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2046329398958321 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 381668980615 371965440000 [47] := branch (takeCase (fun _ => quick 66110806621 (by decide)) (takeCase (fun _ => quick 31409535233843 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 16411766166445 15994518489600 [47] := branch (takeCase (fun _ => quick 72765049480087 (by decide)) (takeCase (fun _ => quick 4504719796063001 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 705705945157135 687764299622400 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [43, 47] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4747640105 4632812800 [47] := branch (takeCase (fun _ => quick 26666973203 (by decide)) (takeCase (fun _ => quick 1789227405149 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3165371384556861 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 204148524515 199316241600 [47] := branch (takeCase (fun _ => quick 1079538598841 (by decide)) (takeCase (fun _ => quick 9381502565143 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 8778386554145 8570703680000 [47] := branch (takeCase (fun _ => quick 26156896538027 (by decide)) (takeCase (fun _ => quick 3832463438422341 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 377470621828235 368540363531200 [47] := branch (takeCase (fun _ => quick 2826543918141569 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [43, 47] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 109195722415 106563072000 [47] := branch (takeCase (fun _ => quick 901646240101 (by decide)) (takeCase (fun _ => quick 31395433498283 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4695416063845 4584633984000 [47] := branch (takeCase (fun _ => quick 27051671749807 (by decide)) (takeCase (fun _ => quick 141275058090881 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 201902890745335 197141683200000 [47] := branch (takeCase (fun _ => quick 1294949498046349 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [43, 47] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2511501615545 2450959033600 [47] := branch (takeCase (fun _ => quick 6797783458787 (by decide)) (takeCase (fun _ => quick 28002129770381 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 107994569468435 105446942059200 [47] := branch (takeCase (fun _ => quick 133498550185769 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [43, 47] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 57764537157535 56372066150400 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_2 : certified 2483875097774005 2425280027788800 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [43, 47] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6_1 : certified 1328584354623305 1296557529836800 [47] := branch (takeCase (fun _ => quick 1690604998685363 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [43, 47] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [43, 47] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 43, 47] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3921963565 3830238720 [47] := branch (takeCase (fun _ => quick 14276040727 (by decide)) (takeCase (fun _ => quick 745440016025 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1343229504870137 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 168644433295 164787315840 [47] := branch (takeCase (fun _ => quick 730684835269 (by decide)) (takeCase (fun _ => quick 41638718799179 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 7251710631685 7085941632000 [47] := branch (takeCase (fun _ => quick 53481929681359 (by decide)) (takeCase (fun _ => quick 807156235801697 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 311823557162455 304695577226880 [47] := branch (takeCase (fun _ => quick 1751441338625773 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [43, 47] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 90205161995 88255083840 [47] := branch (takeCase (fun _ => quick 464645791745 (by decide)) (takeCase (fun _ => quick 8558235946063 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3878821965785 3796974402480 [47] := branch (takeCase (fun _ => quick 28254820843139 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 166789344528755 163271905104000 [47] := branch (takeCase (fun _ => quick 1034408104212233 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [43, 47] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 2074718725885 2030026521600 [47] := branch (takeCase (fun _ => quick 3197235130279 (by decide)) (takeCase (fun _ => quick 669138852566537 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 89212905213055 87337277395200 [47] := branch (takeCase (fun _ => quick 787278296360053 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [43, 47] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 47718530695355 46690769590080 [47] := branch (takeCase (fun _ => quick 121657030628081 (by decide)) (takeCase (fun _ => quick 9003774087923935 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_2 : certified 2051896819900265 2008764246227760 [47] := branch (takeCase (fun _ => quick 5326879964760659 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [43, 47] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 1097526205993165 1073887860165120 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [43, 47] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [43, 47] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 43, 47] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 74517307735 72784588800 [47] := branch (takeCase (fun _ => quick 237439488109 (by decide)) (takeCase (fun _ => quick 7548632520227 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 3204244232605 3131391513600 [47] := branch (takeCase (fun _ => quick 12554262023623 (by decide)) (takeCase (fun _ => quick 944894668513769 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 137782502002015 134651489280000 [47] := branch (takeCase (fun _ => quick 34680138792661 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [43, 47] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1713898077905 1677078233600 [47] := branch (takeCase (fun _ => quick 11807755936283 (by decide)) (takeCase (fun _ => quick 588741549271509 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 73697617349915 72152479459200 [47] := branch (takeCase (fun _ => quick 286891169279441 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [43, 47] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 39419655791815 38575832064000 [47] := branch (takeCase (fun _ => quick 324218725469341 (by decide)) (takeCase (fun _ => quick 12490365831618803 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_2 : certified 1695045199048045 1659637502208000 [47] := branch (takeCase (fun _ => quick 11198021851609687 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [43, 47] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 906652083211745 887247170163200 [47] := branch (takeCase (fun _ => quick 880636869285227 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [43, 47] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [43, 47] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 43, 47] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1415828846965 1382917240320 [47] := branch (takeCase (fun _ => quick 9321826467199 (by decide)) (takeCase (fun _ => quick 227750012685233 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 60880640419495 59496871271040 [47] := branch (takeCase (fun _ => quick 178972727620093 (by decide)) (takeCase (fun _ => quick 10149670140228755 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_3 : certified 2617867538038285 2558396894592000 [47] := branch (takeCase (fun _ => quick 22309696857305719 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [43, 47] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 32564063480195 31864718079040 [47] := branch (takeCase (fun _ => quick 263279826136793 (by decide)) (takeCase (fun _ => quick 7962289600037239 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 1400254729648385 1370907075536880 [47] := branch (takeCase (fun _ => quick 304748415197195 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [43, 47] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 748973460044485 732946137369600 [47] := branch (takeCase (fun _ => quick 5926436518524559 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [43, 47] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [43, 47] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 43, 47] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 26900748092335 26275437619200 [47] := branch (takeCase (fun _ => quick 60526598763109 (by decide)) (takeCase (fun _ => quick 2274169059220907 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 1156732167970405 1130440986662400 [47] := branch (takeCase (fun _ => quick 2566779116683183 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [43, 47] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 618717206123705 605429875142400 [47] := branch (takeCase (fun _ => quick 914275035603683 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [43, 47] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [43, 47] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 43, 47] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 511114213754365 499233324817920 [47] := branch (takeCase (fun _ => quick 65758569284263 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [43, 47] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [43, 47] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 43, 47] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [43, 47] := branch (capEnd (by decide))

private lemma row_3_7_3 : certified 119469975870816805 114256354232832000 [43, 47] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 43, 47] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (takeCase row_3_7_3 (capEnd (by decide)))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [43, 47] := branch (capEnd (by decide))

private lemma row_3_8_2 : certified 98692588762848665 94378263678563760 [43, 47] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 43, 47] := branch (takeCase row_3_8_1 (takeCase row_3_8_2 (capEnd (by decide))))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [43, 47] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 43, 47] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 43, 47] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2683448755 2613895680 [47] := branch (takeCase (fun _ => quick 4872715849 (by decide)) (takeCase (fun _ => quick 1025851954439 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2247794177200295 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 115388296465 112456920960 [47] := branch (takeCase (fun _ => quick 936062600539 (by decide)) (takeCase (fun _ => quick 4112391068309 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4961696747995 4835707008000 [47] := branch (takeCase (fun _ => quick 27838583676817 (by decide)) (takeCase (fun _ => quick 1440192575310911 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 213352960163785 207935460750720 [47] := branch (takeCase (fun _ => quick 875368267564339 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [43, 47] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 61719321365 60228512960 [47] := branch (takeCase (fun _ => quick 427572436127 (by decide)) (takeCase (fun _ => quick 19594384534289 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2653930818695 2591194887120 [47] := branch (takeCase (fun _ => quick 6142708693853 (by decide)) (takeCase (fun _ => quick 1048914069901171 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 114119025203885 111422748976000 [47] := branch (takeCase (fun _ => quick 380582100387479 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [43, 47] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1419544391395 1385364710400 [47] := branch (takeCase (fun _ => quick 3597899743417 (by decide)) (takeCase (fun _ => quick 23633646304151 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 61040408829985 59602168108800 [47] := branch (takeCase (fun _ => quick 76260572044459 (by decide)) (takeCase (fun _ => quick 12293111386880837 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_3 : certified 2624737579689355 2562924714240000 [47] := branch (takeCase (fun _ => quick 5780962099135873 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [43, 47] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 32649521002085 31863497251520 [47] := branch (takeCase (fun _ => quick 5054598173615 (by decide)) (takeCase (fun _ => quick 7264171381888513 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2 : certified 1403929403089655 1370854552207440 [47] := branch (takeCase (fun _ => quick 10578367502298509 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [43, 47] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 750938983047955 732860545697280 [47] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [43, 47] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [43, 47] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 43, 47] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 50985526345 49794712704 [47] := branch (takeCase (fun _ => quick 1212663819187 (by decide)) (takeCase (fun _ => quick 41071477093565 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2192377632835 2142304344288 [47] := branch (takeCase (fun _ => quick 96217690229401 (by decide)) (takeCase (fun _ => quick 3596378065178807 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 94272238211905 92120218502400 [47] := branch (takeCase (fun _ => quick 538992199188043 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [43, 47] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1172667105935 1147353171888 [47] := branch (takeCase (fun _ => quick 43950011243717 (by decide)) (takeCase (fun _ => quick 1261656536600587 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_2 : certified 50424685555205 49362262599636 [47] := branch (takeCase (fun _ => quick 372473437719311 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_3 : certified 2168261478873815 2122603367992800 [47] := branch (takeCase (fun _ => quick 6795472071436781 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [43, 47] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 26971343436505 26391197733120 [47] := branch (takeCase (fun _ => quick 97975695797635 (by decide)) (takeCase (fun _ => quick 8009061678531821 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 1159767767769715 1135421302472640 [47] := branch (takeCase (fun _ => quick 8767414600041481 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [43, 47] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 620340899039615 606999622641456 [47] := branch (takeCase (fun _ => quick 19311557797309301 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [43, 47] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [43, 47] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 43, 47] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 968725000555 946230236160 [47] := branch (takeCase (fun _ => quick 930207013345 (by decide)) (takeCase (fun _ => quick 250533240034031 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2 : certified 41655175023865 40709405387520 [47] := branch (takeCase (fun _ => quick 4808397433891 (by decide)) (takeCase (fun _ => quick 15343390581128525 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3 : certified 1791172526026195 1750525936896000 [47] := branch (takeCase (fun _ => quick 11357971410616297 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [43, 47] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 22280675012765 21802721691520 [47] := branch (takeCase (fun _ => quick 23325935681735 (by decide)) (takeCase (fun _ => quick 6916134061975785 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 958069025548895 938012549137440 [47] := branch (takeCase (fun _ => quick 4108673051432405 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [43, 47] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 512455525293595 501502025164800 [47] := branch (takeCase (fun _ => quick 2953236051757777 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [43, 47] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [43, 47] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 43, 47] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 18405775010545 17978505181824 [47] := branch (takeCase (fun _ => quick 794567698627771 (by decide)) (takeCase (fun _ => quick 7967612721337013 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 791448325453435 773484325208928 [47] := branch (takeCase (fun _ => quick 962178797757361 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [43, 47] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 423332825242535 414254723564528 [47] := branch (takeCase (fun _ => quick 19094888610966269 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [43, 47] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [43, 47] := branch (capEnd (by decide))

private lemma row_4_4_5 : certified 119783499644788915 114560260825754016 [43, 47] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 43, 47] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (takeCase row_4_4_5 (capEnd (by decide)))))))

private lemma row_4_5_1_1 : certified 349709725200355 341591729149440 [47] := branch (takeCase (fun _ => quick 3209086653304249 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [43, 47] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [43, 47] := branch (capEnd (by decide))

private lemma row_4_5_4 : certified 98951586663086495 94636759348190640 [43, 47] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 43, 47] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (takeCase row_4_5_4 (capEnd (by decide))))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [43, 47] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [43, 47] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 43, 47] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [43, 47] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 43, 47] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [43, 47] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 43, 47] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 43, 47] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 34884833815 33980728320 [47] := branch (takeCase (fun _ => quick 249498889261 (by decide)) (takeCase (fun _ => quick 2503831911011 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1500047854045 1461943607040 [47] := branch (takeCase (fun _ => quick 583402840327 (by decide)) (takeCase (fun _ => quick 438489737315753 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 64502057723935 62864347392000 [47] := branch (takeCase (fun _ => quick 423949949941909 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_4 : certified 2773588482129205 2703167710145280 [47] := branch (takeCase (fun _ => quick 23461604036053567 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [43, 47] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 802351177745 782972615040 [47] := branch (takeCase (fun _ => quick 5111502840923 (by decide)) (takeCase (fun _ => quick 137575423992085 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_2 : certified 34501100643035 33685617278880 [47] := branch (takeCase (fun _ => quick 306397895164049 (by decide)) (takeCase (fun _ => quick 3120216885138943 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 1483547327650505 1448499337824000 [47] := branch (takeCase (fun _ => quick 4085482559532083 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [43, 47] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 18454077088135 18009786009600 [47] := branch (takeCase (fun _ => quick 156913582713949 (by decide)) (takeCase (fun _ => quick 5454709218503987 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 793525314789805 774830111731200 [47] := branch (takeCase (fun _ => quick 3157136030407063 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [43, 47] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 424443773027105 414226494084480 [47] := branch (takeCase (fun _ => quick 1680902707835819 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [43, 47] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [43, 47] := branch (capEnd (by decide))

private lemma row_5_1_7 : certified 120097846195832245 114543057647692800 [43, 47] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 43, 47] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (takeCase row_5_1_7 (capEnd (by decide)))))))))

private lemma row_5_2_1_1 : certified 662811842485 647332874496 [47] := branch (takeCase (fun _ => quick 25835623508671 (by decide)) (takeCase (fun _ => quick 1193942280850289 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 28500909226855 27850025714112 [47] := branch (takeCase (fun _ => quick 202979255829949 (by decide)) (takeCase (fun _ => quick 39444695548662227 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 1225539096754765 1197565817817600 [47] := branch (takeCase (fun _ => quick 1970975578417591 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [43, 47] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 15244672377155 14915628316512 [47] := branch (takeCase (fun _ => quick 605844772388249 (by decide)) (takeCase (fun _ => quick 27951766273896919 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 655520912217665 641711009162664 [47] := branch (takeCase (fun _ => quick 12904597961353163 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [43, 47] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 350627464674565 343086423482880 [47] := branch (takeCase (fun _ => quick 273059336966095 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [43, 47] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [43, 47] := branch (capEnd (by decide))

private lemma row_5_2_6 : certified 99211264248730985 94871532503284488 [43, 47] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 43, 47] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (takeCase row_5_2_6 (capEnd (by decide))))))))

private lemma row_5_3_1_1 : certified 12593425007215 12301023651840 [47] := branch (takeCase (fun _ => quick 24452357240869 (by decide)) (takeCase (fun _ => quick 3050493646416875 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 541517275310245 529223585748480 [47] := branch (takeCase (fun _ => quick 3044939380699375 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [43, 47] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 289648775165945 283436086644480 [47] := branch (takeCase (fun _ => quick 169854583554851 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [43, 47] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [43, 47] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [43, 47] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 43, 47] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 239275075137085 233721148421376 [47] := branch (takeCase (fun _ => quick 1691209393143271 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [43, 47] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [43, 47] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 43, 47] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [43, 47] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 43, 47] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [43, 47] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 43, 47] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [43, 47] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 43, 47] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 43, 47] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 453502839595 441749552640 [47] := branch (takeCase (fun _ => quick 4100687615137 (by decide)) (takeCase (fun _ => quick 91207962777647 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 19500622102585 19005270526080 [47] := branch (takeCase (fun _ => quick 135608063958115 (by decide)) (takeCase (fun _ => quick 6404183885106701 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 838526750411155 817236672384000 [47] := branch (takeCase (fun _ => quick 1975917147009193 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [43, 47] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 10430565310685 10178645942080 [47] := branch (takeCase (fun _ => quick 21743351535623 (by decide)) (takeCase (fun _ => quick 2763856714308009 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 448514308359455 437913108371760 [47] := branch (takeCase (fun _ => quick 4161604982335637 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [43, 47] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 239903002145755 234127262899200 [47] := branch (takeCase (fun _ => quick 386850089695633 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [43, 47] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [43, 47] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 43, 47] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 8616553952305 8415328977792 [47] := branch (takeCase (fun _ => quick 113266511177467 (by decide)) (takeCase (fun _ => quick 484948470347381 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 370511819949115 362050403521824 [47] := branch (takeCase (fun _ => quick 12288943246914673 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [43, 47] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 198180740903015 193903205196624 [47] := branch (takeCase (fun _ => quick 7000624198546109 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [43, 47] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [43, 47] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 43, 47] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 163714525093795 159913338055680 [47] := branch (takeCase (fun _ => quick 1262018123315833 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [43, 47] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [43, 47] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 43, 47] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [43, 47] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 43, 47] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [43, 47] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 43, 47] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [43, 47] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 43, 47] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 43, 47] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5895536914735 5742744268800 [47] := branch (takeCase (fun _ => quick 53378519666149 (by decide)) (takeCase (fun _ => quick 2232497326733867 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 253508087333605 247068520473600 [47] := branch (takeCase (fun _ => quick 1020220305936943 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [43, 47] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 135597349038905 132322399193600 [47] := branch (takeCase (fun _ => quick 614946776417123 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [43, 47] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [43, 47] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 43, 47] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 112015201379965 109399278320640 [47] := branch (takeCase (fun _ => quick 931465548982567 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [43, 47] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2_1 : certified 2576349631739195 2520741704638080 [47] := branch (takeCase (fun _ => quick 9342291053601137 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [43, 47] := branch (takeCase row_7_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [43, 47] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 43, 47] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1_1 : certified 2128288826219335 2078873425305600 [47] := branch (takeCase (fun _ => quick 5184996456930589 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [43, 47] := branch (takeCase row_7_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [43, 47] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 43, 47] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [43, 47] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 43, 47] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [43, 47] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 43, 47] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 43, 47] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 76641979891555 74655675578880 [47] := branch (takeCase (fun _ => quick 701499606972217 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [43, 47] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2_1 : certified 1762765537505765 1720191191463360 [47] := branch (takeCase (fun _ => quick 3410129957378351 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [43, 47] := branch (takeCase row_8_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [43, 47] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 43, 47] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1456197617939545 1422190619777664 [47] := branch (takeCase (fun _ => quick 7260447031115011 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [43, 47] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [43, 47] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 43, 47] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [43, 47] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 43, 47] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [43, 47] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 43, 47] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 43, 47] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 996345738590215 970523782609920 [47] := branch (takeCase (fun _ => quick 4571223956348125 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [43, 47] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [43, 47] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 43, 47] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [43, 47] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 43, 47] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [43, 47] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 43, 47] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_9_5 : certified 131288951464929635 120105075267814560 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 43, 47] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (takeCase row_9_5 (capEnd (by decide)))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [43, 47] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 43, 47] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [43, 47] := branch (capEnd (by decide))

private lemma row_10_2_2 : certified 131633491649558405 125865216633542316 [43, 47] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 43, 47] := branch (takeCase row_10_2_1 (takeCase row_10_2_2 (capEnd (by decide))))

private lemma row_10_3_1 : certified 108740710493113465 103801930022565120 [43, 47] := branch (capEnd (by decide))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 43, 47] := branch (takeCase row_10_3_1 (capEnd (by decide)))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 43, 47] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [43, 47] := branch (capEnd (by decide))

private lemma row_11_1_2 : certified 90065020602329435 85892273818209600 [43, 47] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 43, 47] := branch (takeCase row_11_1_1 (takeCase row_11_1_2 (capEnd (by decide))))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [43, 47] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 43, 47] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 43, 47] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [43, 47] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 43, 47] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 43, 47] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 43, 47] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 43, 47] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 43, 47] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 43, 47] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43, 47, 57, 65, 69, 95, 115, 129, 141, 195, 215, 235, 247, 285, 299, 345, 437, 559, 611, 645, 705, 741, 817, 893, 897, 989, 1081, 1235, 1311, 1495, 1677, 1833, 2021, 2185, 2451, 2679, 2795, 2967, 3055, 3243, 3705, 4085, 4465, 4485, 4945, 5405, 5681, 6063, 6555, 8385, 9165, 10105, 10621, 11609, 12255, 12857, 13395, 14053, 14835, 16215, 17043, 18791, 20539, 26273, 28405, 30315, 31863, 34827, 38399, 38571, 42159, 46483, 53105, 56373, 58045, 61617, 64285, 70265, 78819, 85215, 93955, 102695, 115197, 131365, 139449, 159315, 174135, 191995, 192855, 210795, 232415, 244283, 267007, 281865, 308085, 394095, 499187, 575985, 604279, 697245, 732849, 801021, 883177, 1221415, 1335035, 1497561, 1812837, 2495935, 2649531, 3021395, 3664245, 4005105, 4415885, 7487805, 9064185, 11481301, 13247655, 34443903, 57406505]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 172219515 39 31 168403845 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*43^g*47^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*43^g*47^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 47 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 172219515 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 47))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 49^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 49^8 ≤ m := by
      rw [show 49^8=49^7*49 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 172219515*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*43^g*47^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 43),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 172219515 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*47^(h-1)*m
  have en : 3*N*m = 172219515*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (34443903*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 172219515*M = 34443903*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (34443903*M) := (show Odd 34443903 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 43 by decide).pow).mul (show Odd 47 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (47, 1, false)] 49 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*43^e5*47^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := caseK
