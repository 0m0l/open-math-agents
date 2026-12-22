import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum band argument.
Grow the represented interval by the smaller remaining prime. Bound the
larger prime using the size cutoff and monotonicity of abundancy. To
exclude excesses 2 and 6, certify the exponent cases and test the allowed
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
private def period (M : ℕ) := if 3 ∣ M then M/3 else M

private lemma progression {A M x m v : ℕ}
    (eq : A*m+3=M*v) (inv : A*x%M=3) : period M ∣ m+x := by
  have splitA : A*x = 3+M*(A*x/M) := by rw [← inv,Nat.mod_add_div]
  have d : M ∣ 3*(m+x) := by
    have witness : x*(A*m+3) = M*((A*x/M)*m)+3*(m+x) := by
      calc
        _ = (A*x)*m+3*x := by ring
        _ = _ := by nth_rw 1 [splitA]; ring
    rw [eq] at witness
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  unfold period
  split
  next h =>
    have e := Nat.mul_div_cancel' h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) (by rw [e]; exact d)
  next h =>
    exact ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left d

private def progress (A M : ℕ) : ℕ → ℕ → Bool
  | n,0 => decide (10^21 ≤ 1*A*n)
  | n,k+1 =>
    let v := (A*n+3)/M
    decide (¬ (n < v ∧ v-n ∣ n-1)) && progress A M (n+period M) k

private lemma progress_sound {A M m v : ℕ} (pos : 0 < M) (top : 1*A*m < 10^21)
    (eq : A*m+3=M*v) (ad : m < v ∧ v-m ∣ m-1)
    (n k : ℕ) (h : progress A M n k = true)
    (j : ℕ) (hj : m=n+period M*j) : False := by
  induction k generalizing n j with
  | zero =>
    have big : 10^21 ≤ 1*A*n := of_decide_eq_true h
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
  decide (¬ x ∣ 3 ∧ x ∣ A ∧ x ∣ M) ||
  (decide (0 < x ∧ x < period M ∧ A*x%M = 3 ∧ 0 < M) && progress A M (period M-x) k)

private def suspect (N D a p : ℕ) : Prop :=
  p.Prime ∧ D*geomSum p a < N*p^a ∧ ∃ m v : ℕ, 1*(N*p^a)*m < 10^21 ∧
    N*p^a*m+3=D*geomSum p a*v ∧ (m<v ∧ v-m ∣ m-1)

private lemma checkP_sound {N D a p x k : ℕ}
    (h : checkP N D a p x k = true) : ¬ suspect N D a p := by
  rintro ⟨P,defic,m,v,top,eq,ad⟩
  let A := N*p^a
  let M := D*geomSum p a
  change A*m+3=M*v at eq
  unfold checkP at h
  rcases Bool.or_eq_true_iff.mp h with small|big
  · rcases Bool.or_eq_true_iff.mp small with comp|gcd
    · rcases Bool.or_eq_true_iff.mp comp with d|l
      · obtain ⟨lo,hi,d⟩ := of_decide_eq_true d
        rcases (Nat.dvd_prime P).mp d with e|e <;> omega
      · exact defic.not_ge (of_decide_eq_true l)
    · obtain ⟨lo,da,dm⟩ := of_decide_eq_true gcd
      have d : x ∣ A*m+3 := eq ▸ dvd_mul_of_dvd_left dm _
      exact lo ((Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d)
  obtain ⟨a1,run⟩ := Bool.and_eq_true_iff.mp big
  obtain ⟨lo,hi,inv,mp⟩ := of_decide_eq_true a1
  change A*x%M=3 at inv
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
  10^21 ≤ 1*N*49*(4000000*49) ∨ N≤D ∨
  let u := limit N D
  10^21 ≤ 1*N*u*(4000000*49) ∨
  D*(u+1)*(4000000*49+1) ≤ N*u*(4000000*49) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(4000000*49+1) ≤ N*u^2*(4000000*49))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 49 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 1*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 1*N) (sz : 10^21 ≤ B*49^3*(4000000*49)) :
    q ≤ 4000000*p := by
  by_contra! h
  have tq : 4000000*49 ≤ q := by omega
  have pp : 49 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 4000000*49 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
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
  rcases checks with size|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (pu.trans (Nat.le_self_pow aa.ne' p)) qq)))
  have upper : D*geomSum p a*(4000000*49+1) ≤ N*p^a*(4000000*49) := by
    have t : D*(u+1)*(4000000*49+1) ≤ N*u*(4000000*49) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(4000000*49+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-4000000*49 ≤ q-4000000*49 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    49 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    1*(N*p^a)*m < 10^21 → N*p^a*m+3 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 49 n)
    (cap : 10^21 ≤ 1*(N*(49+2*n)^a)*(49+2*n) ∨
      D*(49+2*n)^2 ≤ N*(48+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 49+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left N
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

private def shield (N D : ℕ) := D<N → withinRange N D ∧ (N*48^2 < D*49^2 → 1<Nat.gcd N D) ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧ (D<N → N*48^2 < D*49^2 → 1<Nat.gcd N D) ∧
    (N≤D ∨ D*49^2≤N*48^2 ∨ (¬ x ∣ 3 ∧ x ∣ N ∧ x ∣ D) ∨
    (0<x ∧ x<period D ∧ N*x%D=3 ∧ 10^21 ≤ 1*N*(period D-x)))) : shield N D := by
  intro dt
  refine ⟨h.1,h.2.1 dt,?_⟩
  intro a _ _
  rcases h.2.2 with opp|low|⟨lo,hn,hd⟩|⟨lo,hi,inv,cap⟩
  · exact False.elim (dt.not_ge opp)
  · exact block (n:=0) (by intro i hi; omega) (Or.inr low)
  · intro p m v _ _ _ _ _ _ eq _
    have dn : x ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
    have dz : x ∣ N*p^a*m+3 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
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
    rw [mul_assoc 1,mul_assoc N,← mul_assoc 1] at top
    exact top.not_ge (cap.trans (Nat.mul_le_mul_left _ (by omega)))
private def certified (N D : ℕ) : List ℕ → Prop
  | [] => 1*N*49^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ N*xs.prod*49^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil =>
    intro h
    simp only [List.prod_nil, mul_one] at size
    simp only [one_mul] at h
    exact False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    rw [List.prod_cons,← mul_assoc] at size
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : e ≠ 0) x))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ (N*x^k)*xs.prod*49^2) :
    above N D x k xs := by
  intro e h hx
  apply vacant
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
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
private lemma z_1_1_1_1_1_11_49 : safe 80656653 79626240 1 49 48 :=
  scan_sound 80656653 79626240 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(429389569,74),(3,0),(21,0),(5,0),(3,0),(264835559,58),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(2735132377,44),(3,0),(555160493,40),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3203030833,29),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_145 : safe 80656653 79626240 1 145 6 :=
  scan_sound 80656653 79626240 1 145 [(5,0),(3,0),(2712642899,21),(57,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_1_11 : barrier 80656653 79626240 1 := block (n:=54) (join z_1_1_1_1_1_11_49 z_1_1_1_1_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_49 : safe 80656653 79626240 2 49 48 :=
  scan_sound 80656653 79626240 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(190843214911,0),(7,0),(3,0),(5,0),(156868186639,0),(3,0),(134292642151,0),(105891573439,0),(3,0),(21,0),(21,0),(3,0),(83965260079,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(74370631759,0),(3,0),(315921135511,0),(7,0),(3,0),(21,0),(465844318471,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_145 : safe 80656653 79626240 2 145 6 :=
  scan_sound 80656653 79626240 2 145 [(5,0),(3,0),(21,0),(21,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_1_12 : barrier 80656653 79626240 2 := block (n:=54) (join z_1_1_1_1_1_12_49 z_1_1_1_1_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_13_49 : safe 80656653 79626240 3 49 48 :=
  scan_sound 80656653 79626240 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(10444167439009,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(25548933236713,0),(3,0),(15077837073557,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5494029570097,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_13_145 : safe 80656653 79626240 3 145 6 :=
  scan_sound 80656653 79626240 3 145 [(5,0),(3,0),(51,0),(57,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_1_13 : barrier 80656653 79626240 3 := block (n:=54) (join z_1_1_1_1_1_13_49 z_1_1_1_1_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_14_49 : safe 80656653 79626240 4 49 48 :=
  scan_sound 80656653 79626240 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(980017066656271,0),(3,0),(899093836311391,0),(5,0),(3,0),(1471386573377071,0),(7,0),(3,0),(5,0),(33,0),(3,0),(284769908409151,0),(33,0),(3,0),(2371096392664831,0),(1676915007412831,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3845213098497871,0),(3,0),(3285664124169631,0),(7,0),(3,0),(33,0),(6052954440843391,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_14_145 : safe 80656653 79626240 4 145 6 :=
  scan_sound 80656653 79626240 4 145 [(5,0),(3,0),(11125366864247551,0),(4949682809597551,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_1_14 : barrier 80656653 79626240 4 := block (n:=54) (join z_1_1_1_1_1_14_49 z_1_1_1_1_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_15_49 : safe 80656653 79626240 5 49 48 :=
  scan_sound 80656653 79626240 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(21,0),(3,0),(399,0),(5,0),(3,0),(21,0),(7,0),(3,0),(5,0),(21,0),(3,0),(357,0),(399,0),(3,0),(399,0),(231,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(92072107464409393,0),(3,0),(231,0),(7,0),(3,0),(483,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_15_145 : safe 80656653 79626240 5 145 4 :=
  scan_sound 80656653 79626240 5 145 [(5,0),(3,0),(21,0),(399,0)] (by decide)
private lemma b_1_1_1_1_1_15 : barrier 80656653 79626240 5 := block (n:=52) (join z_1_1_1_1_1_15_49 z_1_1_1_1_1_15_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_16_49 : safe 80656653 79626240 6 49 13 :=
  scan_sound 80656653 79626240 6 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_1_1_1_1_16 : barrier 80656653 79626240 6 := block (n:=13) z_1_1_1_1_1_16_49 (by decide)
private lemma row_1_1_1_1_1_1 : certified 80656653 79626240 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_1_1_11
  · exact b_1_1_1_1_1_12
  · exact b_1_1_1_1_1_13
  · exact b_1_1_1_1_1_14
  · exact b_1_1_1_1_1_15
  · exact b_1_1_1_1_1_16

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_21_49 : safe 3790862691 3744092160 1 49 48 :=
  scan_sound 3790862691 3744092160 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(21,0),(5,0),(3,0),(72122442697,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(113791571831,0),(3,0),(38994786019,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(17445117599,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_21_145 : safe 3790862691 3744092160 1 145 9 :=
  scan_sound 3790862691 3744092160 1 145 [(5,0),(3,0),(25992716317,0),(57,0),(3,0),(5,0),(2617054229,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_1_21 : barrier 3790862691 3744092160 1 := block (n:=57) (join z_1_1_1_1_1_21_49 z_1_1_1_1_1_21_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_22_49 : safe 3790862691 3744092160 2 49 48 :=
  scan_sound 3790862691 3744092160 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(57,0),(5,0),(3,0),(6682822930673,0),(7,0),(3,0),(5,0),(3105745101857,0),(3,0),(12112082375753,0),(12550501983857,0),(3,0),(21,0),(21,0),(3,0),(11574145728257,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(13088530334177,0),(3,0),(2457528425753,0),(7,0),(3,0),(21,0),(18557791788713,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_22_145 : safe 3790862691 3744092160 2 145 9 :=
  scan_sound 3790862691 3744092160 2 145 [(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(3711715675097,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_1_22 : barrier 3790862691 3744092160 2 := block (n:=57) (join z_1_1_1_1_1_22_49 z_1_1_1_1_1_22_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_23_49 : safe 3790862691 3744092160 3 49 48 :=
  scan_sound 3790862691 3744092160 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(1180901089221479,0),(3,0),(542624736414331,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1023605928181151,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_23_145 : safe 3790862691 3744092160 3 145 9 :=
  scan_sound 3790862691 3744092160 3 145 [(5,0),(3,0),(51,0),(57,0),(3,0),(5,0),(51,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_1_23 : barrier 3790862691 3744092160 3 := block (n:=57) (join z_1_1_1_1_1_23_49 z_1_1_1_1_1_23_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_24_49 : safe 3790862691 3744092160 4 49 48 :=
  scan_sound 3790862691 3744092160 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(48381683425008593,0),(5,0),(3,0),(21466462901719553,0),(7,0),(3,0),(5,0),(33,0),(3,0),(51863423615810033,0),(33,0),(3,0),(11412905666220593,0),(159674186701077713,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(287250853970129633,0),(3,0),(58677813544861073,0),(7,0),(3,0),(33,0),(399053895402684593,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_24_145 : safe 3790862691 3744092160 4 145 9 :=
  scan_sound 3790862691 3744092160 4 145 [(5,0),(3,0),(383496802593570353,0),(240528863997072833,0),(3,0),(5,0),(33,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_1_24 : barrier 3790862691 3744092160 4 := block (n:=57) (join z_1_1_1_1_1_24_49 z_1_1_1_1_1_24_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_25_49 : safe 3790862691 3744092160 5 49 16 :=
  scan_sound 3790862691 3744092160 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_1_1_1_1_25 : barrier 3790862691 3744092160 5 := block (n:=16) z_1_1_1_1_1_25_49 (by decide)
private lemma b_1_1_1_1_1_26 : barrier 3790862691 3744092160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1_2 : certified 3790862691 3744092160 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_1_1_21
  · exact b_1_1_1_1_1_22
  · exact b_1_1_1_1_1_23
  · exact b_1_1_1_1_1_24
  · exact b_1_1_1_1_1_25
  · exact b_1_1_1_1_1_26

private lemma row_1_1_1_1_1 : certified 1716099 1658880 [47] := branch (takeCase row_1_1_1_1_1_1 (takeCase row_1_1_1_1_1_2 (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 5484342050218913 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_1_1_2 : certified 39470277 38223360 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_3_11_49 : safe 42667369437 42201907200 1 49 48 :=
  scan_sound 42667369437 42201907200 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(527957145673,0),(3,0),(18099837917,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(35630443297,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_3_11_145 : safe 42667369437 42201907200 1 145 19 :=
  scan_sound 42667369437 42201907200 1 145 [(5,0),(3,0),(1250731658531,0),(57,0),(3,0),(5,0),(1436806727467,0),(3,0),(7,0),(250421512213,0),(3,0),(21,0),(13,0),(3,0),(186344809403,0),(5,0),(3,0),(336174941861,0),(21,0)] (by decide)
private lemma b_1_1_1_1_3_11 : barrier 42667369437 42201907200 1 := block (n:=67) (join z_1_1_1_1_3_11_49 z_1_1_1_1_3_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_3_12_49 : safe 42667369437 42201907200 2 49 48 :=
  scan_sound 42667369437 42201907200 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(3203383964191,0),(3,0),(23748632931319,0),(22879515530191,0),(3,0),(21,0),(21,0),(3,0),(42804268089151,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6457061590111,0),(3,0),(113904411293479,0),(7,0),(3,0),(21,0),(110413499820439,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_3_12_145 : safe 42667369437 42201907200 2 145 19 :=
  scan_sound 42667369437 42201907200 2 145 [(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(194134878333031,0),(3,0),(7,0),(399,0),(3,0),(92403801192271,0),(13,0),(3,0),(265136795253511,0),(5,0),(3,0),(21,0),(188936150406679,0)] (by decide)
private lemma b_1_1_1_1_3_12 : barrier 42667369437 42201907200 2 := block (n:=67) (join z_1_1_1_1_3_12_49 z_1_1_1_1_3_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_3_13_49 : safe 42667369437 42201907200 3 49 48 :=
  scan_sound 42667369437 42201907200 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(6442709698039897,0),(3,0),(5560585662692933,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(20636759981378593,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_3_13_145 : safe 42667369437 42201907200 3 145 19 :=
  scan_sound 42667369437 42201907200 3 145 [(5,0),(3,0),(51,0),(57,0),(3,0),(5,0),(51,0),(3,0),(7,0),(38631304397904877,0),(3,0),(21,0),(13,0),(3,0),(60081160433794307,0),(5,0),(3,0),(40533619917173021,0),(21,0)] (by decide)
private lemma b_1_1_1_1_3_13 : barrier 42667369437 42201907200 3 := block (n:=67) (join z_1_1_1_1_3_13_49 z_1_1_1_1_3_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_3_14_49 : safe 42667369437 42201907200 4 49 35 :=
  scan_sound 42667369437 42201907200 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(33,0),(3,0),(1173298613976637519,0),(33,0),(3,0),(661727539554319,0),(644164635982144879,0),(3,0),(33,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_3_14 : barrier 42667369437 42201907200 4 := block (n:=35) z_1_1_1_1_3_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_3_15_49 : safe 42667369437 42201907200 5 49 3 :=
  scan_sound 42667369437 42201907200 5 49 [(7,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_1_1_3_15 : barrier 42667369437 42201907200 5 := block (n:=3) z_1_1_1_1_3_15_49 (by decide)
private lemma b_1_1_1_1_3_16 : barrier 42667369437 42201907200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_3_1 : certified 42667369437 42201907200 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_1_3_11
  · exact b_1_1_1_1_3_12
  · exact b_1_1_1_1_3_13
  · exact b_1_1_1_1_3_14
  · exact b_1_1_1_1_3_15
  · exact b_1_1_1_1_3_16

private lemma row_1_1_1_1_3 : certified 907816371 879206400 [47] := branch (takeCase row_1_1_1_1_3_1 (takeCase (fun _ => quick 217433895377 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_1_4 : certified 20879776533 20221816320 [47] := branch (takeCase (fun _ => quick 313919285753 (by decide)) (takeCase (fun _ => quick 2632646912599 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_1_5 : certified 480234860259 465101844480 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_1_6 : certified 11045401785957 10697342492160 [47] := branch (takeCase (fun _ => quick 18934340264297 (by decide)) (takeCase (fun _ => quick 811580063453671 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_1_7 : certified 254044241077011 246038877388800 [47] := branch (takeCase (fun _ => quick 2793228738796159 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_1_8 : certified 5843017544771253 5658894180011520 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_1 : certified 74613 69120 [23, 47] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase row_1_1_1_1_3 (takeCase row_1_1_1_1_4 (takeCase row_1_1_1_1_5 (takeCase row_1_1_1_1_6 (takeCase row_1_1_1_1_7 (takeCase row_1_1_1_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_11_49 : safe 1532476407 1516879872 1 49 48 :=
  scan_sound 1532476407 1516879872 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(51,0),(50637048547,1),(3,0),(29464106303,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(381,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_11_145 : safe 1532476407 1516879872 1 145 26 :=
  scan_sound 1532476407 1516879872 1 145 [(5,0),(3,0),(24355433921,0),(57,0),(3,0),(5,0),(56550160921,0),(3,0),(7,0),(17964178855,0),(3,0),(21,0),(13,0),(3,0),(1090613321,0),(5,0),(3,0),(33577994711,0),(21,0),(3,0),(5,0),(11,0),(3,0),(64093212395,0),(684175765,0),(3,0)] (by decide)
private lemma b_1_1_1_2_1_11 : barrier 1532476407 1516879872 1 := block (n:=74) (join z_1_1_1_2_1_11_49 z_1_1_1_2_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_12_49 : safe 1532476407 1516879872 2 49 48 :=
  scan_sound 1532476407 1516879872 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(256063337437,0),(1978031711269,0),(3,0),(21,0),(21,0),(3,0),(3307755210229,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(381,0),(3,0),(3026649891565,0),(7,0),(3,0),(21,0),(4773925368253,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_12_145 : safe 1532476407 1516879872 2 145 26 :=
  scan_sound 1532476407 1516879872 2 145 [(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(4651300671661,0),(3,0),(7,0),(399,0),(3,0),(11264961039013,0),(13,0),(3,0),(12914706920845,0),(5,0),(3,0),(21,0),(7917671234365,0),(3,0),(5,0),(11,0),(3,0),(21,0),(21,0),(3,0)] (by decide)
private lemma b_1_1_1_2_1_12 : barrier 1532476407 1516879872 2 := block (n:=74) (join z_1_1_1_2_1_12_49 z_1_1_1_2_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_13_49 : safe 1532476407 1516879872 3 49 48 :=
  scan_sound 1532476407 1516879872 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(51,0),(882245021587,0),(3,0),(480684825970103,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(381,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_13_145 : safe 1532476407 1516879872 3 145 26 :=
  scan_sound 1532476407 1516879872 3 145 [(5,0),(3,0),(51,0),(57,0),(3,0),(5,0),(51,0),(3,0),(7,0),(860266455396847,0),(3,0),(21,0),(13,0),(3,0),(882696161920097,0),(5,0),(3,0),(1483149500919551,0),(21,0),(3,0),(5,0),(11,0),(3,0),(51,0),(1685882637861397,0),(3,0)] (by decide)
private lemma b_1_1_1_2_1_13 : barrier 1532476407 1516879872 3 := block (n:=74) (join z_1_1_1_2_1_13_49 z_1_1_1_2_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_14_49 : safe 1532476407 1516879872 4 49 48 :=
  scan_sound 1532476407 1516879872 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(3582738551590309,0),(33,0),(3,0),(15614330058011365,0),(57842980343971333,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(381,0),(3,0),(132274628209755589,0),(7,0),(3,0),(33,0),(8381353536439141,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_14_145 : safe 1532476407 1516879872 4 145 26 :=
  scan_sound 1532476407 1516879872 4 145 [(5,0),(3,0),(40027937706782437,0),(158689166950349749,0),(3,0),(5,0),(33,0),(3,0),(7,0),(33,0),(3,0),(284192884747274485,0),(13,0),(3,0),(315246860606596357,0),(5,0),(3,0),(33,0),(33,0),(3,0),(5,0),(11,0),(3,0),(33,0),(667769054704353877,0),(3,0)] (by decide)
private lemma b_1_1_1_2_1_14 : barrier 1532476407 1516879872 4 := block (n:=74) (join z_1_1_1_2_1_14_49 z_1_1_1_2_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_15_49 : safe 1532476407 1516879872 5 49 23 :=
  scan_sound 1532476407 1516879872 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_2_1_15 : barrier 1532476407 1516879872 5 := block (n:=23) z_1_1_1_2_1_15_49 (by decide)
private lemma b_1_1_1_2_1_16 : barrier 1532476407 1516879872 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1_1 : certified 1532476407 1516879872 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_2_1_11
  · exact b_1_1_1_2_1_12
  · exact b_1_1_1_2_1_13
  · exact b_1_1_1_2_1_14
  · exact b_1_1_1_2_1_15
  · exact b_1_1_1_2_1_16

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_21_49 : safe 72026391129 71324955648 1 49 48 :=
  scan_sound 72026391129 71324955648 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(344139669389,0),(3,0),(72638347249,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(381,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_21_145 : safe 72026391129 71324955648 1 145 30 :=
  scan_sound 72026391129 71324955648 1 145 [(5,0),(3,0),(3028663606543,0),(57,0),(3,0),(5,0),(2797105954871,0),(3,0),(7,0),(3835927725065,0),(3,0),(21,0),(13,0),(3,0),(2947398791431,0),(5,0),(3,0),(2811944664793,0),(21,0),(3,0),(5,0),(11,0),(3,0),(4242516775429,0),(4552097987963,0),(3,0),(33,0),(2524558269293,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_1_21 : barrier 72026391129 71324955648 1 := block (n:=78) (join z_1_1_1_2_1_21_49 z_1_1_1_2_1_21_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_22_49 : safe 72026391129 71324955648 2 49 48 :=
  scan_sound 72026391129 71324955648 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(210396033391595,0),(3,0),(21,0),(21,0),(3,0),(219952114790171,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(381,0),(3,0),(385144347649955,0),(7,0),(3,0),(21,0),(441994326697427,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_22_145 : safe 72026391129 71324955648 2 145 30 :=
  scan_sound 72026391129 71324955648 2 145 [(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(89001376870883,0),(3,0),(7,0),(399,0),(3,0),(547320291055979,0),(13,0),(3,0),(537876740969219,0),(5,0),(3,0),(21,0),(267224555646035,0),(3,0),(5,0),(11,0),(3,0),(21,0),(21,0),(3,0),(57,0),(466014224212523,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_1_22 : barrier 72026391129 71324955648 2 := block (n:=78) (join z_1_1_1_2_1_22_49 z_1_1_1_2_1_22_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_23_49 : safe 72026391129 71324955648 3 49 48 :=
  scan_sound 72026391129 71324955648 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(1352303263361501,0),(3,0),(10190068671539449,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(381,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_23_145 : safe 72026391129 71324955648 3 145 30 :=
  scan_sound 72026391129 71324955648 3 145 [(5,0),(3,0),(51,0),(57,0),(3,0),(5,0),(51,0),(3,0),(7,0),(92171323192367681,0),(3,0),(21,0),(13,0),(3,0),(83398005507235951,0),(5,0),(3,0),(55988048446831153,0),(21,0),(3,0),(5,0),(11,0),(3,0),(51,0),(107868349068365051,0),(3,0),(33,0),(159753002460980093,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_1_23 : barrier 72026391129 71324955648 3 := block (n:=78) (join z_1_1_1_2_1_23_49 z_1_1_1_2_1_23_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_24_49 : safe 72026391129 71324955648 4 49 29 :=
  scan_sound 72026391129 71324955648 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(33,0),(3,0)] (by decide)
private lemma b_1_1_1_2_1_24 : barrier 72026391129 71324955648 4 := block (n:=29) z_1_1_1_2_1_24_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_1_25_49 : safe 72026391129 71324955648 5 49 1 :=
  scan_sound 72026391129 71324955648 5 49 [(7,0)] (by decide)
private lemma b_1_1_1_2_1_25 : barrier 72026391129 71324955648 5 := block (n:=1) z_1_1_1_2_1_25_49 (by decide)
private lemma b_1_1_1_2_1_26 : barrier 72026391129 71324955648 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1_2 : certified 72026391129 71324955648 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_2_1_21
  · exact b_1_1_1_2_1_22
  · exact b_1_1_1_2_1_23
  · exact b_1_1_1_2_1_24
  · exact b_1_1_1_2_1_25
  · exact b_1_1_1_2_1_26

private lemma row_1_1_1_2_1 : certified 32605881 31601664 [47] := branch (takeCase row_1_1_1_2_1_1 (takeCase row_1_1_1_2_1_2 (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 65051528180617211 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_1_2_2 : certified 749935263 728155008 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_2_3 : certified 17248511049 16748881920 [47] := branch (takeCase (fun _ => quick 242640709381 (by decide)) (takeCase (fun _ => quick 4692117418763 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_2_4 : certified 396715754127 385225600896 [47] := branch (takeCase (fun _ => quick 621047945027 (by decide)) (takeCase (fun _ => quick 165966216974893 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_2_5 : certified 9124462344921 8860190137344 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_2_6 : certified 209862633933183 203784374475648 [47] := branch (takeCase (fun _ => quick 1658071198062611 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_2_7 : certified 4826840580463209 4687040614256640 [47] := branch (takeCase (fun _ => quick 72891643492532581 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_2 : certified 1417647 1316736 [23, 47] := branch (takeCase row_1_1_1_2_1 (takeCase row_1_1_1_2_2 (takeCase row_1_1_1_2_3 (takeCase row_1_1_1_2_4 (takeCase row_1_1_1_2_5 (takeCase row_1_1_1_2_6 (takeCase row_1_1_1_2_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_1_11_49 : safe 29117051733 28824698880 1 49 48 :=
  scan_sound 29117051733 28824698880 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(51,0),(557871219697,0),(3,0),(657702810533,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(638256344713,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_1_11_145 : safe 29117051733 28824698880 1 145 27 :=
  scan_sound 29117051733 28824698880 1 145 [(5,0),(3,0),(846063885659,0),(57,0),(3,0),(5,0),(1416655280803,0),(3,0),(7,0),(825740060317,0),(3,0),(21,0),(13,0),(3,0),(833992651187,0),(5,0),(3,0),(694603558829,0),(3801,0),(3,0),(5,0),(11,0),(3,0),(1760488079561,0),(1041291726007,0),(3,0),(33,0)] (by decide)
private lemma b_1_1_1_3_1_11 : barrier 29117051733 28824698880 1 := block (n:=75) (join z_1_1_1_3_1_11_49 z_1_1_1_3_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_1_12_49 : safe 29117051733 28824698880 2 49 48 :=
  scan_sound 29117051733 28824698880 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(94938258872911,0),(88532503069159,0),(3,0),(21,0),(21,0),(3,0),(36861728305879,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(55453835431159,0),(3,0),(95716639707391,0),(7,0),(3,0),(21,0),(186630831399151,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_1_12_145 : safe 29117051733 28824698880 2 145 27 :=
  scan_sound 29117051733 28824698880 2 145 [(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(178332625110079,0),(3,0),(7,0),(399,0),(3,0),(189011509023079,0),(13,0),(3,0),(3293280151519,0),(5,0),(3,0),(21,0),(543,0),(3,0),(5,0),(11,0),(3,0),(21,0),(21,0),(3,0),(57,0)] (by decide)
private lemma b_1_1_1_3_1_12 : barrier 29117051733 28824698880 2 := block (n:=75) (join z_1_1_1_3_1_12_49 z_1_1_1_3_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_1_13_49 : safe 29117051733 28824698880 3 49 48 :=
  scan_sound 29117051733 28824698880 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(51,0),(7572738903868033,0),(3,0),(4711580692316237,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(15558463990019977,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_1_13_145 : safe 29117051733 28824698880 3 145 27 :=
  scan_sound 29117051733 28824698880 3 145 [(5,0),(3,0),(51,0),(57,0),(3,0),(5,0),(51,0),(3,0),(7,0),(19153875169548853,0),(3,0),(21,0),(13,0),(3,0),(45875048592113723,0),(5,0),(3,0),(3183631939709669,0),(3801,0),(3,0),(5,0),(11,0),(3,0),(51,0),(9506926767671863,0),(3,0),(33,0)] (by decide)
private lemma b_1_1_1_3_1_13 : barrier 29117051733 28824698880 3 := block (n:=75) (join z_1_1_1_3_1_13_49 z_1_1_1_3_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_1_14_49 : safe 29117051733 28824698880 4 49 40 :=
  scan_sound 29117051733 28824698880 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(398411203855999591,0),(33,0),(3,0),(37198186183708711,0),(792584449285405831,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1477928491952358391,0)] (by decide)
private lemma b_1_1_1_3_1_14 : barrier 29117051733 28824698880 4 := block (n:=40) z_1_1_1_3_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_1_15_49 : safe 29117051733 28824698880 5 49 5 :=
  scan_sound 29117051733 28824698880 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_3_1_15 : barrier 29117051733 28824698880 5 := block (n:=5) z_1_1_1_3_1_15_49 (by decide)
private lemma b_1_1_1_3_1_16 : barrier 29117051733 28824698880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_3_1_1 : certified 29117051733 28824698880 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_3_1_11
  · exact b_1_1_1_3_1_12
  · exact b_1_1_1_3_1_13
  · exact b_1_1_1_3_1_14
  · exact b_1_1_1_3_1_15
  · exact b_1_1_1_3_1_16

private lemma row_1_1_1_3_1 : certified 619511739 600514560 [47] := branch (takeCase row_1_1_1_3_1_1 (takeCase (fun _ => quick 82885905593 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3_2 : certified 14248769997 13836856320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3_3 : certified 327721709931 318272716800 [47] := branch (takeCase (fun _ => quick 4741642342279 (by decide)) (takeCase (fun _ => quick 119150682863657 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_3_4 : certified 7537599328413 7320297507840 [47] := branch (takeCase (fun _ => quick 68020561814033 (by decide)) (takeCase (fun _ => quick 200185535783359 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_3_5 : certified 173364784553499 168366867701760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_3_6 : certified 3987390044730477 3872437982161920 [47] := branch (takeCase (fun _ => quick 58613666319425537 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_3 : certified 26935293 25021440 [23, 47] := branch (takeCase row_1_1_1_3_1 (takeCase row_1_1_1_3_2 (takeCase row_1_1_1_3_3 (takeCase row_1_1_1_3_4 (takeCase row_1_1_1_3_5 (takeCase row_1_1_1_3_6 (capEnd (by decide))))))))

private lemma row_1_1_1_4_1 : certified 11770723041 11409859584 [47] := branch (takeCase (fun _ => quick 78529509133 (by decide)) (takeCase (fun _ => quick 5632153321859 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4_2 : certified 270726629943 262902181248 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4_3 : certified 6226712488689 6047225579520 [47] := branch (takeCase (fun _ => quick 41370358114621 (by decide)) (takeCase (fun _ => quick 4068218412295763 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_4_4 : certified 143214387239847 139086663739776 [47] := branch (takeCase (fun _ => quick 414877298954699 (by decide)) (takeCase (fun _ => quick 93061750939440805 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_4_5 : certified 3293930906516481 3198993741425664 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_4 : certified 511770567 475410816 [23, 47] := branch (takeCase row_1_1_1_4_1 (takeCase row_1_1_1_4_2 (takeCase row_1_1_1_4_3 (takeCase row_1_1_1_4_4 (takeCase row_1_1_1_4_5 (capEnd (by decide)))))))

private lemma row_1_1_1_5_1 : certified 223643737779 216787415040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5_2 : certified 5143805968917 4995143354880 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5_3 : certified 118307537285091 114897329971200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5_4 : certified 2721073357557093 2642647622146560 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_5 : certified 9723640773 9032808960 [23, 47] := branch (takeCase row_1_1_1_5_1 (takeCase row_1_1_1_5_2 (takeCase row_1_1_1_5_3 (takeCase row_1_1_1_5_4 (capEnd (by decide))))))

private lemma row_1_1_1_6_1 : certified 4249231017801 4118960968704 [47] := branch (takeCase (fun _ => quick 10303168802821 (by decide)) (takeCase (fun _ => quick 1813000229924363 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6_2 : certified 97732313409423 94907725653888 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6_3 : certified 2247843208416729 2183049313413120 [47] := branch (takeCase (fun _ => quick 33056604470500021 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_6 : certified 184749174687 171623373696 [23, 47] := branch (takeCase row_1_1_1_6_1 (takeCase row_1_1_1_6_2 (takeCase row_1_1_1_6_3 (capEnd (by decide)))))

private lemma row_1_1_1_7_1 : certified 80735389338219 78260258488320 [47] := branch (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_7_2 : certified 1856913954779037 1803246789335040 [47] := branch (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_7 : certified 3510234319053 3260844103680 [23, 47] := branch (takeCase row_1_1_1_7_1 (takeCase row_1_1_1_7_2 (capEnd (by decide))))

private lemma row_1_1_1_8_1 : certified 1533972397426161 1486944911361024 [47] := branch (takeCase (fun _ => quick 18456842000337469 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_8 : certified 66694452062007 61956037973376 [23, 47] := branch (takeCase row_1_1_1_8_1 (capEnd (by decide)))

private lemma row_1_1_1 : certified 3927 3456 [19, 23, 47] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase row_1_1_1_7 (takeCase row_1_1_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_11_49 : safe 1371163101 1358069760 1 49 48 :=
  scan_sound 1371163101 1358069760 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(6655686109,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(29432581409,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_11_145 : safe 1371163101 1358069760 1 145 32 :=
  scan_sound 1371163101 1358069760 1 145 [(5,0),(3,0),(6638957347,0),(57,0),(3,0),(5,0),(4311137579,0),(3,0),(7,0),(60324876821,0),(3,0),(21,0),(13,0),(3,0),(44167805371,0),(5,0),(3,0),(9623253157,0),(21,0),(3,0),(5,0),(11,0),(3,0),(80548398433,0),(66564582431,0),(3,0),(33,0),(34998550697,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_11 : barrier 1371163101 1358069760 1 := block (n:=80) (join z_1_1_2_1_1_11_49 z_1_1_2_1_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_12_49 : safe 1371163101 1358069760 2 49 48 :=
  scan_sound 1371163101 1358069760 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(21,0),(21,0),(3,0),(3469053549887,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4826961388127,0),(3,0),(765570884903,0),(7,0),(3,0),(21,0),(8268336969623,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_12_145 : safe 1371163101 1358069760 2 145 32 :=
  scan_sound 1371163101 1358069760 2 145 [(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(5719231174247,0),(3,0),(7,0),(399,0),(3,0),(8067590403407,0),(13,0),(3,0),(4311637469447,0),(5,0),(3,0),(21,0),(1717570544663,0),(3,0),(5,0),(11,0),(3,0),(21,0),(21,0),(3,0),(57,0),(15314118533903,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_12 : barrier 1371163101 1358069760 2 := block (n:=80) (join z_1_1_2_1_1_12_49 z_1_1_2_1_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_13_49 : safe 1371163101 1358069760 3 49 48 :=
  scan_sound 1371163101 1358069760 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(89055661975621,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(801546983403041,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_13_145 : safe 1371163101 1358069760 3 145 32 :=
  scan_sound 1371163101 1358069760 3 145 [(5,0),(3,0),(51,0),(57,0),(3,0),(5,0),(51,0),(3,0),(7,0),(292593703392749,0),(3,0),(21,0),(13,0),(3,0),(1176174900749059,0),(5,0),(3,0),(235316148194077,0),(21,0),(3,0),(5,0),(11,0),(3,0),(51,0),(2648877181963679,0),(3,0),(33,0),(3567145964229497,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_13 : barrier 1371163101 1358069760 3 := block (n:=80) (join z_1_1_2_1_1_13_49 z_1_1_2_1_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_14_49 : safe 1371163101 1358069760 4 49 48 :=
  scan_sound 1371163101 1358069760 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(47493378595563023,0),(20698198136398703,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(78873988508107103,0),(3,0),(127354177055277743,0),(7,0),(3,0),(33,0),(54691527550191503,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_14_145 : safe 1371163101 1358069760 4 145 32 :=
  scan_sound 1371163101 1358069760 4 145 [(5,0),(3,0),(170236286112946703,0),(26756380918744703,0),(3,0),(5,0),(33,0),(3,0),(7,0),(33,0),(3,0),(15707519532746303,0),(13,0),(3,0),(364705490250217583,0),(5,0),(3,0),(33,0),(33,0),(3,0),(5,0),(11,0),(3,0),(33,0),(248792556695275103,0),(3,0),(221645430279946703,0),(379180090462816703,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_14 : barrier 1371163101 1358069760 4 := block (n:=80) (join z_1_1_2_1_1_14_49 z_1_1_2_1_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_15_49 : safe 1371163101 1358069760 5 49 23 :=
  scan_sound 1371163101 1358069760 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_15 : barrier 1371163101 1358069760 5 := block (n:=23) z_1_1_2_1_1_15_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_16_49 : safe 1371163101 1358069760 6 49 1 :=
  scan_sound 1371163101 1358069760 6 49 [(7,0)] (by decide)
private lemma b_1_1_2_1_1_16 : barrier 1371163101 1358069760 6 := block (n:=1) z_1_1_2_1_1_16_49 (by decide)
private lemma row_1_1_2_1_1_1 : certified 1371163101 1358069760 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_2_1_1_11
  · exact b_1_1_2_1_1_12
  · exact b_1_1_2_1_1_13
  · exact b_1_1_2_1_1_14
  · exact b_1_1_2_1_1_15
  · exact b_1_1_2_1_1_16

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_21_49 : safe 64444665747 63857571840 1 49 48 :=
  scan_sound 64444665747 63857571840 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1088982688687,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_21_145 : safe 64444665747 63857571840 1 145 38 :=
  scan_sound 64444665747 63857571840 1 145 [(5,0),(3,0),(899621677901,0),(57,0),(3,0),(5,0),(1265126885317,0),(3,0),(7,0),(2003392167163,0),(3,0),(21,0),(13,0),(3,0),(1879222456373,0),(5,0),(3,0),(1341045805931,0),(21,0),(3,0),(5,0),(11,0),(3,0),(2164839604079,0),(1235827033873,0),(3,0),(33,0),(1144228150951,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4299673506379,0),(3,0),(5,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_21 : barrier 64444665747 63857571840 1 := block (n:=86) (join z_1_1_2_1_1_21_49 z_1_1_2_1_1_21_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_22_49 : safe 64444665747 63857571840 2 49 48 :=
  scan_sound 64444665747 63857571840 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(154528858095601,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(73373550083281,0),(3,0),(226122840077449,0),(7,0),(3,0),(21,0),(12918108505369,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_22_145 : safe 64444665747 63857571840 2 145 38 :=
  scan_sound 64444665747 63857571840 2 145 [(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(53234632259401,0),(3,0),(7,0),(399,0),(3,0),(572026115900641,0),(13,0),(3,0),(34274817756841,0),(5,0),(3,0),(21,0),(482116615469209,0),(3,0),(5,0),(11,0),(3,0),(21,0),(21,0),(3,0),(57,0),(561080945503009,0),(3,0),(7,0),(5,0),(3,0),(11,0),(608249222534569,0),(3,0),(5,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_22 : barrier 64444665747 63857571840 2 := block (n:=86) (join z_1_1_2_1_1_22_49 z_1_1_2_1_1_22_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_23_49 : safe 64444665747 63857571840 3 49 48 :=
  scan_sound 64444665747 63857571840 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(16817404760560303,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_23_145 : safe 64444665747 63857571840 3 145 38 :=
  scan_sound 64444665747 63857571840 3 145 [(5,0),(3,0),(51,0),(57,0),(3,0),(5,0),(51,0),(3,0),(7,0),(54665954197653667,0),(3,0),(21,0),(13,0),(3,0),(75561004118802797,0),(5,0),(3,0),(99614471652338291,0),(21,0),(3,0),(5,0),(11,0),(3,0),(51,0),(129890056278343057,0),(3,0),(33,0),(95000664927835351,0),(3,0),(7,0),(5,0),(3,0),(11,0),(136543721962928659,0),(3,0),(5,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_1_1_23 : barrier 64444665747 63857571840 3 := block (n:=86) (join z_1_1_2_1_1_23_49 z_1_1_2_1_1_23_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_24_49 : safe 64444665747 63857571840 4 49 31 :=
  scan_sound 64444665747 63857571840 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_1_2_1_1_24 : barrier 64444665747 63857571840 4 := block (n:=31) z_1_1_2_1_1_24_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_25_49 : safe 64444665747 63857571840 5 49 1 :=
  scan_sound 64444665747 63857571840 5 49 [(7,0)] (by decide)
private lemma b_1_1_2_1_1_25 : barrier 64444665747 63857571840 5 := block (n:=1) z_1_1_2_1_1_25_49 (by decide)
private lemma b_1_1_2_1_1_26 : barrier 64444665747 63857571840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1_2 : certified 64444665747 63857571840 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_2_1_1_21
  · exact b_1_1_2_1_1_22
  · exact b_1_1_2_1_1_23
  · exact b_1_1_2_1_1_24
  · exact b_1_1_2_1_1_25
  · exact b_1_1_2_1_1_26

private lemma row_1_1_2_1_1 : certified 29173683 28293120 [47] := branch (takeCase row_1_1_2_1_1_1 (takeCase row_1_1_2_1_1_2 (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 12940556019853969 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_2_1_2 : certified 670994709 651920640 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_1_3 : certified 15432878307 14995353600 [47] := branch (takeCase (fun _ => quick 167525367407 (by decide)) (takeCase (fun _ => quick 9098086802881 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_1_4 : certified 354956201061 344894311680 [47] := branch (takeCase (fun _ => quick 2218810925929 (by decide)) (takeCase (fun _ => quick 157610095884007 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_1_5 : certified 8163992624403 7932570347520 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_1_6 : certified 187771830361269 182449119171840 [47] := branch (takeCase (fun _ => quick 786983912903641 (by decide)) (takeCase (fun _ => quick 15643964283524983 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_1_7 : certified 4318752098309187 4196329742131200 [47] := branch (takeCase (fun _ => quick 54646641990730127 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_1 : certified 1268421 1178880 [23, 47] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase row_1_1_2_1_3 (takeCase row_1_1_2_1_4 (takeCase row_1_1_2_1_5 (takeCase row_1_1_2_1_6 (takeCase row_1_1_2_1_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_11_49 : safe 26052098919 25871228928 1 49 48 :=
  scan_sound 26052098919 25871228928 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_11_145 : safe 26052098919 25871228928 1 145 48 :=
  scan_sound 26052098919 25871228928 1 145 [(5,0),(3,0),(959396840113,0),(57,0),(3,0),(5,0),(1109240963465,0),(3,0),(7,0),(334915697207,0),(3,0),(21,0),(13,0),(3,0),(1489382417593,0),(5,0),(3,0),(453172581223,0),(21,0),(3,0),(5,0),(11,0),(3,0),(502179240763,0),(1143800716613,0),(3,0),(33,0),(1448543710163,0),(3,0),(7,0),(5,0),(3,0),(11,0),(715171659719,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(57,0),(69,0),(3,0),(827151818173,0),(5,0),(3,0),(1999926961483,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_11_241 : safe 26052098919 25871228928 1 241 24 :=
  scan_sound 26052098919 25871228928 1 241 [(33,0),(3,0),(5,0),(13,0),(3,0),(21,0),(11,0),(3,0),(392744176645,0),(7,0),(3,0),(33,0),(5,0),(3,0),(2194288763353,0),(51,0),(3,0),(5,0),(1372649073713,0),(3,0),(141,0),(832948254815,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_2_1_11 : barrier 26052098919 25871228928 1 := block (n:=120) (join z_1_1_2_2_1_11_49 (join z_1_1_2_2_1_11_145 z_1_1_2_2_1_11_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_12_49 : safe 26052098919 25871228928 2 49 48 :=
  scan_sound 26052098919 25871228928 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_12_145 : safe 26052098919 25871228928 2 145 48 :=
  scan_sound 26052098919 25871228928 2 145 [(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(87214363968221,0),(3,0),(7,0),(399,0),(3,0),(144983422375253,0),(13,0),(3,0),(212956638534077,0),(5,0),(3,0),(21,0),(160012315399277,0),(3,0),(5,0),(11,0),(3,0),(21,0),(21,0),(3,0),(57,0),(229154257324181,0),(3,0),(7,0),(5,0),(3,0),(11,0),(320971378420925,0),(3,0),(5,0),(7,0),(3,0),(13,0),(305597045790149,0),(3,0),(155253405517277,0),(249236774427149,0),(3,0),(21,0),(5,0),(3,0),(57,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_12_241 : safe 26052098919 25871228928 2 241 24 :=
  scan_sound 26052098919 25871228928 2 241 [(24474553366181,0),(3,0),(5,0),(13,0),(3,0),(87101363197901,0),(11,0),(3,0),(526824845707013,0),(7,0),(3,0),(21,0),(5,0),(3,0),(407444780505341,0),(417864482482853,0),(3,0),(5,0),(399,0),(3,0),(315647172378581,0),(412868447329805,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_2_1_12 : barrier 26052098919 25871228928 2 := block (n:=120) (join z_1_1_2_2_1_12_49 (join z_1_1_2_2_1_12_145 z_1_1_2_2_1_12_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_13_49 : safe 26052098919 25871228928 3 49 48 :=
  scan_sound 26052098919 25871228928 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_13_145 : safe 26052098919 25871228928 3 145 48 :=
  scan_sound 26052098919 25871228928 3 145 [(5,0),(3,0),(51,0),(57,0),(3,0),(5,0),(51,0),(3,0),(7,0),(1152232859914751,0),(3,0),(21,0),(13,0),(3,0),(12004642539278161,0),(5,0),(3,0),(23407569050848783,0),(21,0),(3,0),(5,0),(11,0),(3,0),(51,0),(39671262330611141,0),(3,0),(33,0),(29966143011047363,0),(3,0),(7,0),(5,0),(3,0),(11,0),(58706138585350703,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(57,0),(69,0),(3,0),(64634405319699181,0),(5,0),(3,0),(88504377063019243,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_13_241 : safe 26052098919 25871228928 3 241 24 :=
  scan_sound 26052098919 25871228928 3 241 [(33,0),(3,0),(5,0),(13,0),(3,0),(6069,0),(11,0),(3,0),(26599574154658309,0),(7,0),(3,0),(33,0),(5,0),(3,0),(51441505507392433,0),(51,0),(3,0),(5,0),(84601644061847609,0),(3,0),(141,0),(18302821641943031,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_2_1_13 : barrier 26052098919 25871228928 3 := block (n:=120) (join z_1_1_2_2_1_13_49 (join z_1_1_2_2_1_13_145 z_1_1_2_2_1_13_241)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_14_49 : safe 26052098919 25871228928 4 49 41 :=
  scan_sound 26052098919 25871228928 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_2_2_1_14 : barrier 26052098919 25871228928 4 := block (n:=41) z_1_1_2_2_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_1_15_49 : safe 26052098919 25871228928 5 49 5 :=
  scan_sound 26052098919 25871228928 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_2_2_1_15 : barrier 26052098919 25871228928 5 := block (n:=5) z_1_1_2_2_1_15_49 (by decide)
private lemma b_1_1_2_2_1_16 : barrier 26052098919 25871228928 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1_1 : certified 26052098919 25871228928 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_2_2_1_11
  · exact b_1_1_2_2_1_12
  · exact b_1_1_2_2_1_13
  · exact b_1_1_2_2_1_14
  · exact b_1_1_2_2_1_15
  · exact b_1_1_2_2_1_16

private lemma row_1_1_2_2_1 : certified 554299977 538983936 [47] := branch (takeCase row_1_1_2_2_1_1 (takeCase (fun _ => quick 62187686155 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2_2 : certified 12748899471 12419088192 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2_3 : certified 293224687833 285661486080 [47] := branch (takeCase (fun _ => quick 1085325667253 (by decide)) (takeCase (fun _ => quick 166762283282779 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_2_4 : certified 6744167820159 6570236637504 [47] := branch (takeCase (fun _ => quick 61733055920659 (by decide)) (takeCase (fun _ => quick 1629334232687069 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_2_5 : certified 155115859863657 151115465120256 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_2_6 : certified 3567664776864111 3475655720223552 [47] := branch (takeCase (fun _ => quick 3144975748907491 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_2 : certified 24099999 22457664 [23, 47] := branch (takeCase row_1_1_2_2_1 (takeCase row_1_1_2_2_2 (takeCase row_1_1_2_2_3 (takeCase row_1_1_2_2_4 (takeCase row_1_1_2_2_5 (takeCase row_1_1_2_2_6 (capEnd (by decide))))))))

private lemma row_1_1_2_3_1 : certified 10531699563 10242109440 [47] := branch (takeCase (fun _ => quick 68185849223 (by decide)) (takeCase (fun _ => quick 4643813984809 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3_2 : certified 242229089949 235995271680 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3_3 : certified 5571269068827 5428318003200 [47] := branch (takeCase (fun _ => quick 72037976600087 (by decide)) (takeCase (fun _ => quick 1102518809824921 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_3_4 : certified 128139188583021 124851740828160 [47] := branch (takeCase (fun _ => quick 1583271667941889 (by decide)) (takeCase (fun _ => quick 41406542932331727 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_3_5 : certified 2947201337409483 2871590465802240 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_3 : certified 457899981 426754560 [23, 47] := branch (takeCase row_1_1_2_3_1 (takeCase row_1_1_2_3_2 (takeCase row_1_1_2_3_3 (takeCase row_1_1_2_3_4 (takeCase row_1_1_2_3_5 (capEnd (by decide)))))))

private lemma row_1_1_2_4_1 : certified 200102291697 194601494016 [47] := branch (takeCase (fun _ => quick 2610541822781 (by decide)) (takeCase (fun _ => quick 90828169410643 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4_2 : certified 4602352709031 4483942757952 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4_3 : certified 105854112307713 103138791828480 [47] := branch (takeCase (fun _ => quick 1274801431888493 (by decide)) (takeCase (fun _ => quick 44902007130420259 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4_4 : certified 2434644583077399 2372200320450624 [47] := branch (takeCase (fun _ => quick 24598199934014491 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_4 : certified 8700099639 8108395584 [23, 47] := branch (takeCase row_1_1_2_4_1 (takeCase row_1_1_2_4_2 (takeCase row_1_1_2_4_3 (takeCase row_1_1_2_4_4 (capEnd (by decide))))))

private lemma row_1_1_2_5_1 : certified 3801943542243 3697429800960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_5_2 : certified 87444701471589 85194944997120 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5_3 : certified 2011228133846547 1959637794508800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_5 : certified 165301893141 154059575040 [23, 47] := branch (takeCase row_1_1_2_5_1 (takeCase row_1_1_2_5_2 (takeCase row_1_1_2_5_3 (capEnd (by decide)))))

private lemma row_1_1_2_6_1 : certified 72236927302617 70251167632896 [47] := branch (takeCase (fun _ => quick 578229771658421 (by decide)) (takeCase (fun _ => quick 37393895705502811 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_6_2 : certified 1661449327960191 1618703987541312 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_6 : certified 3140735969679 2927131984704 [23, 47] := branch (takeCase row_1_1_2_6_1 (takeCase row_1_1_2_6_2 (capEnd (by decide))))

private lemma row_1_1_2_7_1 : certified 1372501618749723 1334772186439680 [47] := branch (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_7 : certified 59673983423901 55615507768320 [23, 47] := branch (takeCase row_1_1_2_7_1 (capEnd (by decide)))

private lemma row_1_1_2 : certified 66759 58944 [19, 23, 47] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase row_1_1_2_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_11_49 : safe 23309772717 23091609600 1 49 48 :=
  scan_sound 23309772717 23091609600 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(514392941837,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(874126822417,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_11_145 : safe 23309772717 23091609600 1 145 35 :=
  scan_sound 23309772717 23091609600 1 145 [(5,0),(3,0),(819760149491,0),(57,0),(3,0),(5,0),(777106449787,0),(3,0),(7,0),(798934513093,0),(3,0),(21,0),(13,0),(3,0),(912392431883,0),(5,0),(3,0),(389532449621,0),(21,0),(3,0),(5,0),(11,0),(3,0),(302675591249,0),(1455794575663,0),(3,0),(33,0),(321760694041,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1355971966069,0),(3,0)] (by decide)
private lemma b_1_1_3_1_1_11 : barrier 23309772717 23091609600 1 := block (n:=83) (join z_1_1_3_1_1_11_49 z_1_1_3_1_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_12_49 : safe 23309772717 23091609600 2 49 48 :=
  scan_sound 23309772717 23091609600 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(21,0),(21,0),(3,0),(1656755116111,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(46682298837871,0),(3,0),(39590360648119,0),(7,0),(3,0),(21,0),(72686545757479,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_12_145 : safe 23309772717 23091609600 2 145 35 :=
  scan_sound 23309772717 23091609600 2 145 [(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(43500129068791,0),(3,0),(7,0),(399,0),(3,0),(212275918651231,0),(13,0),(3,0),(140396520779671,0),(5,0),(3,0),(21,0),(56083940510119,0),(3,0),(5,0),(11,0),(3,0),(21,0),(21,0),(3,0),(57,0),(112875918774559,0),(3,0),(7,0),(5,0),(3,0),(11,0),(247550159382679,0),(3,0)] (by decide)
private lemma b_1_1_3_1_1_12 : barrier 23309772717 23091609600 2 := block (n:=83) (join z_1_1_3_1_1_12_49 z_1_1_3_1_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_13_49 : safe 23309772717 23091609600 3 49 48 :=
  scan_sound 23309772717 23091609600 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(5570809227860213,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8059387874483473,0),(3,0),(33,0),(7,0),(3,0),(69,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_13_145 : safe 23309772717 23091609600 3 145 35 :=
  scan_sound 23309772717 23091609600 3 145 [(5,0),(3,0),(51,0),(57,0),(3,0),(5,0),(51,0),(3,0),(7,0),(25426509071111197,0),(3,0),(21,0),(13,0),(3,0),(34070616424105427,0),(5,0),(3,0),(28518804462626381,0),(21,0),(3,0),(5,0),(11,0),(3,0),(51,0),(20314913483776687,0),(3,0),(33,0),(38975529714910441,0),(3,0),(7,0),(5,0),(3,0),(11,0),(37248643200482989,0),(3,0)] (by decide)
private lemma b_1_1_3_1_1_13 : barrier 23309772717 23091609600 3 := block (n:=83) (join z_1_1_3_1_1_13_49 z_1_1_3_1_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_14_49 : safe 23309772717 23091609600 4 49 43 :=
  scan_sound 23309772717 23091609600 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(293711497528009759,0),(958250426193537919,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(56677288158796399,0),(3,0),(577604716286924479,0),(7,0)] (by decide)
private lemma b_1_1_3_1_1_14 : barrier 23309772717 23091609600 4 := block (n:=43) z_1_1_3_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_1_15_49 : safe 23309772717 23091609600 5 49 6 :=
  scan_sound 23309772717 23091609600 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_3_1_1_15 : barrier 23309772717 23091609600 5 := block (n:=6) z_1_1_3_1_1_15_49 (by decide)
private lemma b_1_1_3_1_1_16 : barrier 23309772717 23091609600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1_1 : certified 23309772717 23091609600 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_3_1_1_11
  · exact b_1_1_3_1_1_12
  · exact b_1_1_3_1_1_13
  · exact b_1_1_3_1_1_14
  · exact b_1_1_3_1_1_15
  · exact b_1_1_3_1_1_16

private lemma row_1_1_3_1_1 : certified 495952611 481075200 [47] := branch (takeCase row_1_1_3_1_1_1 (takeCase (fun _ => quick 205615093697 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_3_1_2 : certified 11406910053 11084774400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_1_3 : certified 262358931219 254969856000 [47] := branch (takeCase (fun _ => quick 1571141113471 (by decide)) (takeCase (fun _ => quick 150744121289393 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_1_4 : certified 6034255418037 5864326732800 [47] := branch (takeCase (fun _ => quick 18546381026777 (by decide)) (takeCase (fun _ => quick 4067658716291191 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_1_5 : certified 138787874614851 134879534899200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_1_6 : certified 3192121116141573 3102229322726400 [47] := branch (takeCase (fun _ => quick 1063729301712713 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_1 : certified 21563157 20044800 [23, 47] := branch (takeCase row_1_1_3_1_1 (takeCase row_1_1_3_1_2 (takeCase row_1_1_3_1_3 (takeCase row_1_1_3_1_4 (takeCase row_1_1_3_1_5 (takeCase row_1_1_3_1_6 (capEnd (by decide))))))))

private lemma row_1_1_3_2_1 : certified 9423099609 9164482560 [47] := branch (takeCase (fun _ => quick 20237579701 (by decide)) (takeCase (fun _ => quick 5166403908443 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2_2 : certified 216731291007 211164952320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2_3 : certified 4984819693161 4857175756800 [47] := branch (takeCase (fun _ => quick 11601961342309 (by decide)) (takeCase (fun _ => quick 2109397914507947 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_2_4 : certified 114650852942703 111715424259840 [47] := branch (takeCase (fun _ => quick 261475691763683 (by decide)) (takeCase (fun _ => quick 47677149460576909 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_2_5 : certified 2636969617682169 2569455139829760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_2 : certified 409699983 381853440 [23, 47] := branch (takeCase row_1_1_3_2_1 (takeCase row_1_1_3_2_2 (takeCase row_1_1_3_2_3 (takeCase row_1_1_3_2_4 (takeCase row_1_1_3_2_5 (capEnd (by decide)))))))

private lemma row_1_1_3_3_1 : certified 179038892571 174149222400 [47] := branch (takeCase (fun _ => quick 1787342928919 (by decide)) (takeCase (fun _ => quick 12247000653977 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3_2 : certified 4117894529133 4012688332800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3_3 : certified 94711574170059 92299087872000 [47] := branch (takeCase (fun _ => quick 1408398508569511 (by decide)) (takeCase (fun _ => quick 19062561527688713 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3_4 : certified 2178366205911357 2122886277273600 [47] := branch (takeCase (fun _ => quick 4669420006806257 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_3 : certified 7784299677 7256217600 [23, 47] := branch (takeCase row_1_1_3_3_1 (takeCase row_1_1_3_3_2 (takeCase row_1_1_3_3_3 (takeCase row_1_1_3_3_4 (capEnd (by decide))))))

private lemma row_1_1_3_4_1 : certified 3401738958849 3308859279360 [47] := branch (takeCase (fun _ => quick 51330584804461 (by decide)) (takeCase (fun _ => quick 911826322887203 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_4_2 : certified 78239996053527 76241632561920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4_3 : certified 1799519909231121 1753695418060800 [47] := branch (takeCase (fun _ => quick 4853324160448669 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_4 : certified 147901693863 137869136640 [23, 47] := branch (takeCase row_1_1_3_4_1 (takeCase row_1_1_3_4_2 (takeCase row_1_1_3_4_3 (capEnd (by decide)))))

private lemma row_1_1_3_5_1 : certified 64633040218131 62868350361600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_5_2 : certified 1486559925017013 1448591572915200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 2810132183397 2619514598400 [23, 47] := branch (takeCase row_1_1_3_5_1 (takeCase row_1_1_3_5_2 (capEnd (by decide))))

private lemma row_1_1_3_6_1 : certified 1228027764144489 1194498680924160 [47] := branch (takeCase (fun _ => quick 13792312318738021 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_6 : certified 53392511484543 49770778371840 [23, 47] := branch (takeCase row_1_1_3_6_1 (capEnd (by decide)))

private lemma row_1_1_3 : certified 1134903 1002240 [19, 23, 47] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase row_1_1_3_6 (capEnd (by decide))))))))

private lemma row_1_1_4_1_1 : certified 8431194387 8178370560 [47] := branch (takeCase (fun _ => quick 120034063487 (by decide)) (takeCase (fun _ => quick 4531051101361 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_4_1_2 : certified 193917470901 188443288320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_1_3 : certified 4460101830723 4334536396800 [47] := branch (takeCase (fun _ => quick 52289605336463 (by decide)) (takeCase (fun _ => quick 79472355258529 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_1_4 : certified 102582342106629 99694677891840 [47] := branch (takeCase (fun _ => quick 1533696342720841 (by decide)) (takeCase (fun _ => quick 43373655705263623 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_1_5 : certified 2359393868452467 2292977932277760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_1 : certified 366573669 340765440 [23, 47] := branch (takeCase row_1_1_4_1_1 (takeCase row_1_1_4_1_2 (takeCase row_1_1_4_1_3 (takeCase row_1_1_4_1_4 (takeCase row_1_1_4_1_5 (capEnd (by decide)))))))

private lemma row_1_1_4_2_1 : certified 160192693353 155797959168 [47] := branch (takeCase (fun _ => quick 638893023077 (by decide)) (takeCase (fun _ => quick 14341480961707 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2_2 : certified 3684431947119 3589844642496 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2_3 : certified 84741934783737 82572918359040 [47] := branch (takeCase (fun _ => quick 31040637817877 (by decide)) (takeCase (fun _ => quick 17158844375283451 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2_4 : certified 1949064500025951 1899183613839552 [47] := branch (takeCase (fun _ => quick 1461754503360691 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_2 : certified 6964899711 6491581632 [23, 47] := branch (takeCase row_1_1_4_2_1 (takeCase row_1_1_4_2_2 (takeCase row_1_1_4_2_3 (takeCase row_1_1_4_2_4 (capEnd (by decide))))))

private lemma row_1_1_4_3_1 : certified 3043661173707 2960570142720 [47] := branch (takeCase (fun _ => quick 16409995157927 (by decide)) (takeCase (fun _ => quick 638887436849161 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3_2 : certified 70004206995261 68216470371840 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3_3 : certified 1610096760891003 1569102175641600 [47] := branch (takeCase (fun _ => quick 17915588245270583 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_3 : certified 132333094509 123357089280 [23, 47] := branch (takeCase row_1_1_4_3_1 (takeCase row_1_1_4_3_2 (takeCase row_1_1_4_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_4_1 : certified 57829562300433 56251241630208 [47] := branch (takeCase (fun _ => quick 281087717175965 (by decide)) (takeCase (fun _ => quick 38345789627939059 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4_2 : certified 1330079932909959 1296122359229376 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 2514328795671 2343801734592 [23, 47] := branch (takeCase row_1_1_4_4_1 (takeCase row_1_1_4_4_2 (capEnd (by decide))))

private lemma row_1_1_4_5_1 : certified 1098761683708227 1068773999892480 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_5 : certified 47772247117749 44532249995520 [23, 47] := branch (takeCase row_1_1_4_5_1 (capEnd (by decide)))

private lemma row_1_1_4 : certified 19293351 17038272 [19, 23, 47] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase row_1_1_4_5 (capEnd (by decide)))))))

private lemma row_1_1_5_1_1 : certified 143330304579 139032391680 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_1_2 : certified 3296597005317 3203538024960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_1_3 : certified 75821731122291 73687167590400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_1_4 : certified 1743899815812693 1694810647595520 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_1 : certified 6231752373 5793016320 [23, 47] := branch (takeCase row_1_1_5_1_1 (takeCase row_1_1_5_1_2 (takeCase row_1_1_5_1_3 (takeCase row_1_1_5_1_4 (capEnd (by decide))))))

private lemma row_1_1_5_2_1 : certified 2723275787001 2648567061504 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2_2 : certified 62635343101023 61027399375488 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2_3 : certified 1440612891323529 1403740542597120 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_2 : certified 118403295087 110356960896 [23, 47] := branch (takeCase row_1_1_5_2_1 (takeCase row_1_1_5_2_2 (takeCase row_1_1_5_2_3 (capEnd (by decide)))))

private lemma row_1_1_5_3_1 : certified 51742239953019 50329725788160 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3_2 : certified 1190071518919437 1159680765035520 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 2249662606653 2097071907840 [23, 47] := branch (takeCase row_1_1_5_3_1 (takeCase row_1_1_5_3_2 (capEnd (by decide))))

private lemma row_1_1_5_4_1 : certified 983102559107361 956271741594624 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_4 : certified 42743589526407 39844655899776 [23, 47] := branch (takeCase row_1_1_5_4_1 (capEnd (by decide)))

private lemma row_1_1_5 : certified 327986967 289650816 [19, 23, 47] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase row_1_1_5_4 (capEnd (by decide))))))

private lemma row_1_1_6_1_1 : certified 2436615177843 2363550750720 [47] := branch (takeCase (fun _ => quick 34419996172703 (by decide)) (takeCase (fun _ => quick 1096917005539729 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_6_1_2 : certified 56042149090389 54460148547840 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_1_3 : certified 1288969429078947 1252681897881600 [47] := branch (takeCase (fun _ => quick 18271661693089967 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_1 : certified 105939790341 98481281280 [23, 47] := branch (takeCase row_1_1_6_1_1 (takeCase row_1_1_6_1_2 (takeCase row_1_1_6_1_3 (capEnd (by decide)))))

private lemma row_1_1_6_2_1 : certified 46295688379017 45025641801216 [47] := branch (takeCase (fun _ => quick 517314437218757 (by decide)) (takeCase (fun _ => quick 30043429102357579 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2_2 : certified 1064800832717391 1037465829836352 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_2 : certified 2012856016479 1876068408384 [23, 47] := branch (takeCase row_1_1_6_2_1 (takeCase row_1_1_6_2_2 (capEnd (by decide))))

private lemma row_1_1_6_3_1 : certified 879618079201323 855605371760640 [47] := branch (takeCase (fun _ => quick 1322950476669383 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_3 : certified 38244264313101 35650223823360 [23, 47] := branch (takeCase row_1_1_6_3_1 (capEnd (by decide)))

private lemma row_1_1_6 : certified 5575778439 4924064064 [19, 23, 47] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase row_1_1_6_3 (capEnd (by decide)))))

private lemma row_1_1_7_1_1 : certified 41422458023331 40180362854400 [47] := branch (takeCase (fun _ => quick 288546363324079 (by decide)) (takeCase (fun _ => quick 29366015912169857 (by decide)) (capEnd (by decide))))

private lemma row_1_1_7_1_2 : certified 952716534536613 925822527436800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7_1 : certified 1800976435797 1674181785600 [23, 47] := branch (takeCase row_1_1_7_1_1 (takeCase row_1_1_7_1_2 (capEnd (by decide))))

private lemma row_1_1_7_2_1 : certified 787026702443289 765435912376320 [47] := branch (takeCase (fun _ => quick 5236096114645621 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7_2 : certified 34218552280143 31893163015680 [23, 47] := branch (takeCase row_1_1_7_2_1 (capEnd (by decide)))

private lemma row_1_1_7 : certified 94788233463 83709089280 [19, 23, 47] := branch (takeCase row_1_1_7_1 (takeCase row_1_1_7_2 (capEnd (by decide))))

private lemma row_1_1_8_1_1 : certified 704181786396627 683066168616960 [47] := branch (takeCase (fun _ => quick 57 (by decide)) (capEnd (by decide)))

private lemma row_1_1_8_1 : certified 30616599408549 28461090359040 [23, 47] := branch (takeCase row_1_1_8_1_1 (capEnd (by decide)))

private lemma row_1_1_8 : certified 1611399968871 1423054517952 [19, 23, 47] := branch (takeCase row_1_1_8_1 (capEnd (by decide)))

private lemma row_1_1 : certified 231 192 [17, 19, 23, 47] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (capEnd (by decide))))))))))

private lemma row_1_2_1_1_1 : certified 18877089 18385920 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (takeCase (fun _ => quick 4389 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))))))

private lemma row_1_2_1_1_2 : certified 434173047 423642240 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (takeCase (fun _ => quick 4389 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_1_3 : certified 9985980081 9744537600 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (takeCase (fun _ => quick 4389 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_1_4 : certified 229677541863 224125130880 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_1_5 : certified 5282583462849 5154878776320 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_1_6 : certified 121499419645527 118562212621440 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_1_7 : certified 2794486651847121 2726930891059200 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_1 : certified 820743 766080 [23, 47] := branch (takeCase row_1_2_1_1_1 (takeCase row_1_2_1_1_2 (takeCase row_1_2_1_1_3 (takeCase row_1_2_1_1_4 (takeCase row_1_2_1_1_5 (takeCase row_1_2_1_1_6 (takeCase row_1_2_1_1_7 (capEnd (by decide)))))))))

private lemma row_1_2_1_2_1 : certified 358664691 350251776 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (takeCase (fun _ => quick 4389 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2_2 : certified 8249287893 8070384672 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (takeCase (fun _ => quick 4389 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2_3 : certified 189733621539 185633441280 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_2_4 : certified 4363873295397 4269583743264 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_2_5 : certified 100369085794131 98200440688896 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_2_6 : certified 2308488973265013 2258610150438432 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_2 : certified 15594117 14593824 [23, 47] := branch (takeCase row_1_2_1_2_1 (takeCase row_1_2_1_2_2 (takeCase row_1_2_1_2_3 (takeCase row_1_2_1_2_4 (takeCase row_1_2_1_2_5 (takeCase row_1_2_1_2_6 (capEnd (by decide))))))))

private lemma row_1_2_1_3_1 : certified 6814629129 6655703040 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (takeCase (fun _ => quick 4389 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3_2 : certified 156736469967 153358490880 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3_3 : certified 3604938809241 3527522611200 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3_4 : certified 82913592612543 81133297378560 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_3_5 : certified 1907012630088489 1866066117027840 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_3 : certified 296288223 277320960 [23, 47] := branch (takeCase row_1_2_1_3_1 (takeCase row_1_2_1_3_2 (takeCase row_1_2_1_3_3 (takeCase row_1_2_1_3_4 (takeCase row_1_2_1_3_5 (capEnd (by decide)))))))

private lemma row_1_2_1_4_1 : certified 129477953451 126459277056 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4_2 : certified 2977992929373 2913832508832 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4_3 : certified 68493837375579 67023416839680 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4_4 : certified 1575358259638317 1541543856449184 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_4 : certified 5629476237 5269136544 [23, 47] := branch (takeCase row_1_2_1_4_1 (takeCase row_1_2_1_4_2 (takeCase row_1_2_1_4_3 (takeCase row_1_2_1_4_4 (capEnd (by decide))))))

private lemma row_1_2_1_5_1 : certified 2460081115569 2402727183360 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_5_2 : certified 56581865658087 55362838849920 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5_3 : certified 1301382910136001 1273445407180800 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_5 : certified 106960048503 100113632640 [23, 47] := branch (takeCase row_1_2_1_5_1 (takeCase row_1_2_1_5_2 (takeCase row_1_2_1_5_3 (capEnd (by decide)))))

private lemma row_1_2_1_6_1 : certified 46741541195811 45651817403136 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_6_2 : certified 1075055447503653 1051893959330592 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_6 : certified 2032240921557 1902159058464 [23, 47] := branch (takeCase row_1_2_1_6_1 (takeCase row_1_2_1_6_2 (capEnd (by decide))))

private lemma row_1_2_1_7_1 : certified 888089282720409 867384531578880 [47] := branch (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_7 : certified 38612577509583 36141022149120 [23, 47] := branch (takeCase row_1_2_1_7_1 (capEnd (by decide)))

private lemma row_1_2_1 : certified 43197 38304 [19, 23, 47] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase row_1_2_1_7 (capEnd (by decide)))))))))

private lemma row_1_2_2_1_1 : certified 320910513 313582080 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (takeCase (fun _ => quick 4389 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_2_1_2 : certified 7380941799 7225453760 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_1_3 : certified 169761661377 166198502400 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_1_4 : certified 3904518211671 3822578621120 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_1_5 : certified 89803918868433 87919321351680 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_1_6 : certified 2065490133973959 2022144404154560 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_1 : certified 13952631 13065920 [23, 47] := branch (takeCase row_1_2_2_1_1 (takeCase row_1_2_2_1_2 (takeCase row_1_2_2_1_3 (takeCase row_1_2_2_1_4 (takeCase row_1_2_2_1_5 (takeCase row_1_2_2_1_6 (capEnd (by decide))))))))

private lemma row_1_2_2_2_1 : certified 6097299747 5973738624 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2_2 : certified 140237894181 137644894128 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2_3 : certified 3225471566163 3166081470720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2_4 : certified 74185846021749 72820122732336 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_2_5 : certified 1706274458500227 1674863071749504 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_2 : certified 265099989 248905776 [23, 47] := branch (takeCase row_1_2_2_2_1 (takeCase row_1_2_2_2_2 (takeCase row_1_2_2_2_3 (takeCase row_1_2_2_2_4 (takeCase row_1_2_2_2_5 (capEnd (by decide)))))))

private lemma row_1_2_2_3_1 : certified 115848695193 113516712960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3_2 : certified 2664519989439 2615614261120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3_3 : certified 61283959757097 60163857868800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3_4 : certified 1409531074413231 1383773460845440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_3 : certified 5036899791 4729863040 [23, 47] := branch (takeCase row_1_2_2_3_1 (takeCase row_1_2_2_3_2 (takeCase row_1_2_2_3_3 (takeCase row_1_2_2_3_4 (capEnd (by decide))))))

private lemma row_1_2_2_4_1 : certified 2201125208667 2156833225344 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_4_2 : certified 50625879799341 49697032233968 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4_3 : certified 1164395235384843 1143121609432320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_4 : certified 95701096029 89868051056 [23, 47] := branch (takeCase row_1_2_2_4_1 (takeCase row_1_2_2_4_2 (takeCase row_1_2_2_4_3 (capEnd (by decide)))))

private lemma row_1_2_2_5_1 : certified 41821378964673 40979846960640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5_2 : certified 961891716187479 944243973718080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 1818320824551 1707493623360 [23, 47] := branch (takeCase row_1_2_2_5_1 (takeCase row_1_2_2_5_2 (capEnd (by decide))))

private lemma row_1_2_2_6_1 : certified 794606200328787 778617107931264 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_6 : certified 34548095666469 32442379497136 [23, 47] := branch (takeCase row_1_2_2_6_1 (capEnd (by decide)))

private lemma row_1_2_2 : certified 734349 653296 [19, 23, 47] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase row_1_2_2_6 (capEnd (by decide))))))))

private lemma row_1_2_3_1_1 : certified 5455478721 5331916800 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (takeCase (fun _ => quick 4389 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_1_2 : certified 125476010583 122856249600 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_1_3 : certified 2885948243409 2825915904000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_1_4 : certified 66376809598407 64996287955200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_1_5 : certified 1526666620763361 1494914845132800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_1 : certified 237194727 222163200 [23, 47] := branch (takeCase row_1_2_3_1_1 (takeCase row_1_2_3_1_2 (takeCase row_1_2_3_1_3 (takeCase row_1_2_3_1_4 (takeCase row_1_2_3_1_5 (capEnd (by decide)))))))

private lemma row_1_2_3_2_1 : certified 103654095699 101573015040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2_2 : certified 2384044201077 2340411554880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2_3 : certified 54833016624771 53833697971200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2_4 : certified 1261159382369733 1238179285546560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_2 : certified 4506699813 4232208960 [23, 47] := branch (takeCase row_1_2_3_2_1 (takeCase row_1_2_3_2_2 (takeCase row_1_2_3_2_3 (takeCase row_1_2_3_2_4 (capEnd (by decide))))))

private lemma row_1_2_3_3_1 : certified 1969427818281 1930153881600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3_2 : certified 45296839820463 44473962355200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3_3 : certified 1041827315870649 1022981557248000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_3 : certified 85627296447 80423078400 [23, 47] := branch (takeCase row_1_2_3_3_1 (takeCase row_1_2_3_3_2 (takeCase row_1_2_3_3_3 (capEnd (by decide)))))

private lemma row_1_2_3_4_1 : certified 37419128547339 36673190346240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4_2 : certified 860639956588797 845011427561280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 1626918632493 1528049597760 [23, 47] := branch (takeCase row_1_2_3_4_1 (takeCase row_1_2_3_4_2 (capEnd (by decide))))

private lemma row_1_2_3_5_1 : certified 710963442399441 696790883174400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_5 : certified 30911454017367 29032953465600 [23, 47] := branch (takeCase row_1_2_3_5_1 (capEnd (by decide)))

private lemma row_1_2_3 : certified 12483933 11108160 [19, 23, 47] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase row_1_2_3_5 (capEnd (by decide)))))))

private lemma row_1_2_4_1_1 : certified 92743138257 90643607040 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_1_2 : certified 2133092179911 2088579778880 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_1_3 : certified 49061120137953 48041111731200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_1_4 : certified 1128405763172919 1104949346634560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_1 : certified 4032310359 3776816960 [23, 47] := branch (takeCase row_1_2_4_1_1 (takeCase row_1_2_4_1_2 (takeCase row_1_2_4_1_3 (takeCase row_1_2_4_1_4 (capEnd (by decide))))))

private lemma row_1_2_4_2_1 : certified 1762119626883 1726760714112 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2_2 : certified 40528751418309 39787444787664 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2_3 : certified 932161282621107 915183178479360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 76613896821 71948363088 [23, 47] := branch (takeCase row_1_2_4_2_1 (takeCase row_1_2_4_2_2 (takeCase row_1_2_4_2_3 (capEnd (by decide)))))

private lemma row_1_2_4_3_1 : certified 33480272910777 32812985748480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3_2 : certified 770046276947871 756065879954560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_3 : certified 1455664039599 1367207739520 [23, 47] := branch (takeCase row_1_2_4_3_1 (takeCase row_1_2_4_3_2 (capEnd (by decide))))

private lemma row_1_2_4_4_1 : certified 636125185304763 623451261401472 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_4 : certified 27657616752381 25977135891728 [23, 47] := branch (takeCase row_1_2_4_4_1 (capEnd (by decide)))

private lemma row_1_2_4 : certified 212226861 188840848 [19, 23, 47] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase row_1_2_4_4 (capEnd (by decide))))))

private lemma row_1_2_5_1_1 : certified 1576633350369 1540942341120 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_5_1_2 : certified 36262567058487 35505879776640 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_1_3 : certified 834039042345201 816699440793600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_1 : certified 68549276103 64205930880 [23, 47] := branch (takeCase row_1_2_5_1_1 (takeCase row_1_2_5_1_2 (takeCase row_1_2_5_1_3 (capEnd (by decide)))))

private lemma row_1_2_5_2_1 : certified 29956033657011 29354951598336 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2_2 : certified 688988774111253 676387009744992 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_2 : certified 1302436245957 1223122983264 [23, 47] := branch (takeCase row_1_2_5_2_1 (takeCase row_1_2_5_2_2 (capEnd (by decide))))

private lemma row_1_2_5_3_1 : certified 569164639483209 557821127485440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_3 : certified 24746288673183 23242546978560 [23, 47] := branch (takeCase row_1_2_5_3_1 (capEnd (by decide)))

private lemma row_1_2_5 : certified 3607856637 3210296544 [19, 23, 47] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase row_1_2_5_3 (capEnd (by decide)))))

private lemma row_1_2_6_1_1 : certified 26802766956273 26196020820480 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_2_6_1_2 : certified 616463639994279 603599979738560 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6_1 : certified 1165337693751 1091500867520 [23, 47] := branch (takeCase row_1_2_6_1_1 (takeCase row_1_2_6_1_2 (capEnd (by decide))))

private lemma row_1_2_6_2_1 : certified 509252572169187 499034196630144 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6_2 : certified 22141416181269 20793091526256 [23, 47] := branch (takeCase row_1_2_6_2_1 (capEnd (by decide)))

private lemma row_1_2_6 : certified 61333562829 54575043376 [19, 23, 47] := branch (takeCase row_1_2_6_1 (takeCase row_1_2_6_2 (capEnd (by decide))))

private lemma row_1_2_7_1_1 : certified 455647038256641 445332354969600 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_2_7_1 : certified 19810740793767 18555514790400 [23, 47] := branch (takeCase row_1_2_7_1_1 (capEnd (by decide)))

private lemma row_1_2_7_2_1 : certified 8657293726876179 8483581362170880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_7_2 : certified 376404075081573 353482556757120 [23, 47] := branch (takeCase row_1_2_7_2_1 (capEnd (by decide)))

private lemma row_1_2_7 : certified 1042670568093 927775739520 [19, 23, 47] := branch (takeCase row_1_2_7_1 (takeCase row_1_2_7_2 (capEnd (by decide))))

private lemma row_1_2_8_1_1 : certified 7745999650362897 7570650035504640 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_2_8_1 : certified 336782593494039 315443751479360 [23, 47] := branch (takeCase row_1_2_8_1_1 (capEnd (by decide)))

private lemma row_1_2_8 : certified 17725399657581 15772187573968 [19, 23, 47] := branch (takeCase row_1_2_8_1 (capEnd (by decide)))

private lemma row_1_2 : certified 2541 2128 [17, 19, 23, 47] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_11_49 : safe 9759455013 9714401280 1 49 48 :=
  scan_sound 9759455013 9714401280 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_11_145 : safe 9759455013 9714401280 1 145 48 :=
  scan_sound 9759455013 9714401280 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(57,0),(69,0),(3,0),(418571377007,0),(5,0),(3,0),(281247693929,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_11_241 : safe 9759455013 9714401280 1 241 48 :=
  scan_sound 9759455013 9714401280 1 241 [(363,0),(3,0),(5,0),(13,0),(3,0),(21,0),(11,0),(3,0),(76635594503,0),(7,0),(3,0),(33,0),(5,0),(3,0),(59205056099,0),(51,0),(3,0),(5,0),(42321525163,0),(3,0),(141,0),(109093235077,0),(3,0),(7,0),(17,0),(3,0),(21,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(231,0),(3,0),(849602111921,0),(982244057407,0),(3,0),(966090715283,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(613291914421,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_11_337 : safe 9759455013 9714401280 1 337 48 :=
  scan_sound 9759455013 9714401280 1 337 [(571451956183,0),(3,0),(11,0),(7,0),(3,0),(540967240133,0),(21,0),(3,0),(1133404739687,0),(5,0),(3,0),(1135406183009,0),(19,0),(3,0),(5,0),(69,0),(3,0),(7,0),(561,0),(3,0),(13,0),(57,0),(3,0),(806560059257,0),(5,0),(3,0),(870785898779,0),(17,0),(3,0),(5,0),(892455067363,0),(3,0),(1091342443031,0),(13,0),(3,0),(11,0),(365761177759,0),(3,0),(7,0),(5,0),(3,0),(21,0),(327984603451,0),(3,0),(5,0),(7,0),(3,0),(1338456026921,0)] (by decide)
private lemma b_1_3_1_1_1_11 : barrier 9759455013 9714401280 1 := block (n:=192) (join (join z_1_3_1_1_1_11_49 z_1_3_1_1_1_11_145) (join z_1_3_1_1_1_11_241 z_1_3_1_1_1_11_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_12_49 : safe 9759455013 9714401280 2 49 48 :=
  scan_sound 9759455013 9714401280 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_12_145 : safe 9759455013 9714401280 2 145 48 :=
  scan_sound 9759455013 9714401280 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(12167326074439,0),(3,0),(118797385434319,0),(148122421394911,0),(3,0),(21,0),(5,0),(3,0),(57,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_12_241 : safe 9759455013 9714401280 2 241 48 :=
  scan_sound 9759455013 9714401280 2 241 [(930303397351,0),(3,0),(5,0),(13,0),(3,0),(130906933920031,0),(11,0),(3,0),(205763400456199,0),(7,0),(3,0),(21,0),(5,0),(3,0),(231482401036591,0),(105269127850471,0),(3,0),(5,0),(399,0),(3,0),(166453432491511,0),(145455912274399,0),(3,0),(7,0),(17,0),(3,0),(94343115183199,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(130258469989039,0),(3,0),(57,0),(114782834363959,0),(3,0),(21,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_12_337 : safe 9759455013 9714401280 2 337 48 :=
  scan_sound 9759455013 9714401280 2 337 [(44099062464679,0),(3,0),(11,0),(7,0),(3,0),(21,0),(57,0),(3,0),(57,0),(5,0),(3,0),(21,0),(19,0),(3,0),(5,0),(97008387055399,0),(3,0),(7,0),(21,0),(3,0),(13,0),(412920601482271,0),(3,0),(167309172456199,0),(5,0),(3,0),(21,0),(17,0),(3,0),(5,0),(217944848870959,0),(3,0),(21,0),(13,0),(3,0),(11,0),(440864888508151,0),(3,0),(7,0),(5,0),(3,0),(134724169112911,0),(360173013115231,0),(3,0),(5,0),(7,0),(3,0),(21,0)] (by decide)
private lemma b_1_3_1_1_1_12 : barrier 9759455013 9714401280 2 := block (n:=192) (join (join z_1_3_1_1_1_12_49 z_1_3_1_1_1_12_145) (join z_1_3_1_1_1_12_241 z_1_3_1_1_1_12_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_13_49 : safe 9759455013 9714401280 3 49 48 :=
  scan_sound 9759455013 9714401280 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_13_145 : safe 9759455013 9714401280 3 145 48 :=
  scan_sound 9759455013 9714401280 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(57,0),(69,0),(3,0),(6644804023342463,0),(5,0),(3,0),(26006971549490249,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_13_241 : safe 9759455013 9714401280 3 241 48 :=
  scan_sound 9759455013 9714401280 3 241 [(363,0),(3,0),(5,0),(13,0),(3,0),(357,0),(11,0),(3,0),(21744171778658567,0),(7,0),(3,0),(33,0),(5,0),(3,0),(9422712711126059,0),(51,0),(3,0),(5,0),(27186889695013507,0),(3,0),(141,0),(42130769968425613,0),(3,0),(7,0),(17,0),(3,0),(357,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(231,0),(3,0),(13958278367611361,0),(58847543788419823,0),(3,0),(40509123820777787,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(75792729703359901,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_13_337 : safe 9759455013 9714401280 3 337 48 :=
  scan_sound 9759455013 9714401280 3 337 [(58702260258219127,0),(3,0),(11,0),(7,0),(3,0),(33400671628734797,0),(21,0),(3,0),(51,0),(5,0),(3,0),(15295984160674289,0),(19,0),(3,0),(5,0),(69,0),(3,0),(7,0),(561,0),(3,0),(13,0),(57,0),(3,0),(68940999037614713,0),(5,0),(3,0),(38245691887113299,0),(17,0),(3,0),(5,0),(4996878279506347,0),(3,0),(173312967016927031,0),(13,0),(3,0),(11,0),(126579762135879439,0),(3,0),(7,0),(5,0),(3,0),(21,0),(51,0),(3,0),(5,0),(7,0),(3,0),(149894776545107081,0)] (by decide)
private lemma b_1_3_1_1_1_13 : barrier 9759455013 9714401280 3 := block (n:=192) (join (join z_1_3_1_1_1_13_49 z_1_3_1_1_1_13_145) (join z_1_3_1_1_1_13_241 z_1_3_1_1_1_13_337)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_14_49 : safe 9759455013 9714401280 4 49 48 :=
  scan_sound 9759455013 9714401280 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_14_145 : safe 9759455013 9714401280 4 145 8 :=
  scan_sound 9759455013 9714401280 4 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_3_1_1_1_14 : barrier 9759455013 9714401280 4 := block (n:=56) (join z_1_3_1_1_1_14_49 z_1_3_1_1_1_14_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_1_15_49 : safe 9759455013 9714401280 5 49 10 :=
  scan_sound 9759455013 9714401280 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_3_1_1_1_15 : barrier 9759455013 9714401280 5 := block (n:=10) z_1_3_1_1_1_15_49 (by decide)
private lemma b_1_3_1_1_1_16 : barrier 9759455013 9714401280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1_1 : certified 9759455013 9714401280 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_3_1_1_1_11
  · exact b_1_3_1_1_1_12
  · exact b_1_3_1_1_1_13
  · exact b_1_3_1_1_1_14
  · exact b_1_3_1_1_1_15
  · exact b_1_3_1_1_1_16

private lemma row_1_3_1_1_1 : certified 207647979 202383360 [47] := branch (takeCase row_1_3_1_1_1_1 (takeCase (fun _ => quick 120174225833 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_1_2 : certified 4775903517 4663249920 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_1_3 : certified 109845780891 107263180800 [47] := branch (takeCase (fun _ => quick 1167431782039 (by decide)) (takeCase (fun _ => quick 78797093197337 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_1_4 : certified 2526452960493 2467061591040 [47] := branch (takeCase (fun _ => quick 19787218367873 (by decide)) (takeCase (fun _ => quick 24916651649359 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_1_5 : certified 58108418091339 56742425026560 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_1_6 : certified 1336493616100797 1305075784043520 [47] := branch (takeCase (fun _ => quick 1889961383906417 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_1 : certified 9028173 8432640 [23, 47] := branch (takeCase row_1_3_1_1_1 (takeCase row_1_3_1_1_2 (takeCase row_1_3_1_1_3 (takeCase row_1_3_1_1_4 (takeCase row_1_3_1_1_5 (takeCase row_1_3_1_1_6 (capEnd (by decide))))))))

private lemma row_1_3_1_2_1 : certified 3945311601 3855403008 [47] := branch (takeCase (fun _ => quick 7509821629 (by decide)) (takeCase (fun _ => quick 1341402537683 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2_2 : certified 90742166823 88834910976 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2_3 : certified 2087069836929 2043363594240 [47] := branch (takeCase (fun _ => quick 23334166753261 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2_4 : certified 48002606249367 46997523309312 [47] := branch (takeCase (fun _ => quick 58381137735323 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_2_5 : certified 1104059943735441 1080943196755968 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_2 : certified 171535287 160641792 [23, 47] := branch (takeCase row_1_3_1_2_1 (takeCase row_1_3_1_2_2 (takeCase row_1_3_1_2_3 (takeCase row_1_3_1_2_4 (takeCase row_1_3_1_2_5 (capEnd (by decide)))))))

private lemma row_1_3_1_3_1 : certified 74960920419 73262776320 [47] := branch (takeCase (fun _ => quick 60854619631 (by decide)) (takeCase (fun _ => quick 1389650370113 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_3_2 : certified 1724101169637 1688096471040 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3_3 : certified 39654326901651 38829271449600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3_4 : certified 912049518737973 893076295956480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_3 : certified 3259170453 3052615680 [23, 47] := branch (takeCase row_1_3_1_3_1 (takeCase row_1_3_1_3_2 (takeCase row_1_3_1_3_3 (takeCase row_1_3_1_3_4 (capEnd (by decide))))))

private lemma row_1_3_1_4_1 : certified 1424257487961 1392002869248 [47] := branch (takeCase (fun _ => quick 5723306511925 (by decide)) (takeCase (fun _ => quick 280694265699035 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4_2 : certified 32757922223103 32074066112256 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4_3 : certified 753432211131369 737761520701440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_4 : certified 61924238607 58000119552 [23, 47] := branch (takeCase row_1_3_1_4_1 (takeCase row_1_3_1_4_2 (takeCase row_1_3_1_4_3 (capEnd (by decide)))))

private lemma row_1_3_1_5_1 : certified 27060892271259 26448064634880 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5_2 : certified 622400522238957 609407489295360 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 1176560533533 1102002693120 [23, 47] := branch (takeCase row_1_3_1_5_1 (takeCase row_1_3_1_5_2 (capEnd (by decide))))

private lemma row_1_3_1_6_1 : certified 514156953153921 502513238181888 [47] := branch (takeCase (fun _ => quick 3326843972878573 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_6 : certified 22354650137127 20938051590912 [23, 47] := branch (takeCase row_1_3_1_6_1 (capEnd (by decide)))

private lemma row_1_3_1 : certified 475167 421632 [19, 23, 47] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase row_1_3_1_6 (capEnd (by decide))))))))

private lemma row_1_3_2_1_1 : certified 3530015643 3451760640 [47] := branch (takeCase (fun _ => quick 7022943383 (by decide)) (takeCase (fun _ => quick 389708765209 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_1_2 : certified 81190359789 79534318080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_1_3 : certified 1867378275147 1829433139200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_1_4 : certified 42949700328381 42077106024960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_1_5 : certified 987843107552763 967773582397440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_1 : certified 153478941 143823360 [23, 47] := branch (takeCase row_1_3_2_1_1 (takeCase row_1_3_2_1_2 (takeCase row_1_3_2_1_3 (takeCase row_1_3_2_1_4 (takeCase row_1_3_2_1_5 (capEnd (by decide)))))))

private lemma row_1_3_2_2_1 : certified 67070297217 65756040192 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2_2 : certified 1542616835991 1515128759424 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2_3 : certified 35480187227793 34850701301760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2_4 : certified 816044306239239 801568869775488 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_2 : certified 2916099879 2739835008 [23, 47] := branch (takeCase row_1_3_2_2_1 (takeCase row_1_3_2_2_2 (takeCase row_1_3_2_2_3 (takeCase row_1_3_2_2_4 (capEnd (by decide))))))

private lemma row_1_3_2_3_1 : certified 1274335647123 1249537351680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3_2 : certified 29309719883829 28791423144960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3_3 : certified 674123557328067 662254796390400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_3 : certified 55405897701 52064056320 [23, 47] := branch (takeCase row_1_3_2_3_1 (takeCase row_1_3_2_3_2 (takeCase row_1_3_2_3_3 (capEnd (by decide)))))

private lemma row_1_3_2_4_1 : certified 24212377295337 23741382269952 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4_2 : certified 556884677792751 547041016470144 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 1052712056319 989224261248 [23, 47] := branch (takeCase row_1_3_2_4_1 (takeCase row_1_3_2_4_2 (capEnd (by decide))))

private lemma row_1_3_2_5_1 : certified 460035168611403 451086435717120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_5 : certified 20001529070061 18795268154880 [23, 47] := branch (takeCase row_1_3_2_5_1 (capEnd (by decide)))

private lemma row_1_3_2_6_1 : certified 8740668203616657 8570642451213312 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_6 : certified 380029052331159 357110102133888 [23, 47] := branch (takeCase row_1_3_2_6_1 (capEnd (by decide)))

private lemma row_1_3_2 : certified 8077839 7191168 [19, 23, 47] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase row_1_3_2_5 (takeCase row_1_3_2_6 (capEnd (by decide))))))))

private lemma row_1_3_3_1_1 : certified 60010265931 58691174400 [47] := branch (takeCase (fun _ => quick 721670371879 (by decide)) (takeCase (fun _ => quick 33553406488457 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_3_1_2 : certified 1380236116413 1352342476800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_1_3 : certified 31745430677499 31106322432000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_1_4 : certified 730144905582477 715447861401600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_1 : certified 2609141997 2445465600 [23, 47] := branch (takeCase row_1_3_3_1_1 (takeCase row_1_3_3_1_2 (takeCase row_1_3_3_1_3 (takeCase row_1_3_3_1_4 (capEnd (by decide))))))

private lemma row_1_3_3_2_1 : certified 1140195052689 1118066872320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2_2 : certified 26224486211847 25762124183040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2_3 : certified 603163182872481 592575442329600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 49573697943 46586119680 [23, 47] := branch (takeCase row_1_3_3_2_1 (takeCase row_1_3_3_2_2 (takeCase row_1_3_3_2_3 (capEnd (by decide)))))

private lemma row_1_3_3_3_1 : certified 21663706001091 21246205132800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3_2 : certified 498265238025093 489547976601600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_3 : certified 941900260917 885258547200 [23, 47] := branch (takeCase row_1_3_3_3_1 (takeCase row_1_3_3_3_2 (capEnd (by decide))))

private lemma row_1_3_3_4_1 : certified 411610414020729 403680832081920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_4 : certified 17896104957423 16820034670080 [23, 47] := branch (takeCase row_1_3_3_4_1 (capEnd (by decide)))

private lemma row_1_3_3_5_1 : certified 7820597866393851 7669938744115200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_5 : certified 340025994191037 319580781004800 [23, 47] := branch (takeCase row_1_3_3_5_1 (capEnd (by decide)))

private lemma row_1_3_3 : certified 137323263 122273280 [19, 23, 47] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase row_1_3_3_4 (takeCase row_1_3_3_5 (capEnd (by decide)))))))

private lemma row_1_3_4_1_1 : certified 1020174520827 997761208320 [47] := branch (takeCase (fun _ => quick 9079659237047 (by decide)) (takeCase (fun _ => quick 512504644947961 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_4_1_2 : certified 23464013979021 22990081175040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_1_3 : certified 539672321517483 528813440409600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_1 : certified 44355413949 41573383680 [23, 47] := branch (takeCase row_1_3_4_1_1 (takeCase row_1_3_4_1_2 (takeCase row_1_3_4_1_3 (capEnd (by decide)))))

private lemma row_1_3_4_2_1 : certified 19383315895713 19007351018496 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2_2 : certified 445816265601399 437961046384512 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_2 : certified 842752865031 791972959104 [23, 47] := branch (takeCase row_1_3_4_2_1 (takeCase row_1_3_4_2_2 (capEnd (by decide))))

private lemma row_1_3_4_3_1 : certified 368283002018547 361189557411840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_3_2 : certified 8470509046426581 8322409385364480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_3 : certified 16012304435589 15049564892160 [23, 47] := branch (takeCase row_1_3_4_3_1 (takeCase row_1_3_4_3_2 (capEnd (by decide))))

private lemma row_1_3_4_4_1 : certified 6997377038352393 6862651478885376 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_4 : certified 304233784276191 285943811620224 [23, 47] := branch (takeCase row_1_3_4_4_1 (capEnd (by decide)))

private lemma row_1_3_4 : certified 2334495471 2078669184 [19, 23, 47] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase row_1_3_4_3 (takeCase row_1_3_4_4 (capEnd (by decide))))))

private lemma row_1_3_5_1_1 : certified 17342966854059 16961951784960 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_5_1_2 : certified 398888237643357 390831639045120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_1 : certified 754042037133 706747991040 [23, 47] := branch (takeCase row_1_3_5_1_1 (takeCase row_1_3_5_1_2 (capEnd (by decide))))

private lemma row_1_3_5_2_1 : certified 329516370227121 323125181503488 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_2_2 : certified 7578876515223783 7445342723809536 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_2 : certified 14326798705527 13463549229312 [23, 47] := branch (takeCase row_1_3_5_2_1 (takeCase row_1_3_5_2_2 (capEnd (by decide))))

private lemma row_1_3_5_3_1 : certified 6260811034315299 6140226546155520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_3 : certified 272209175405013 255842772756480 [23, 47] := branch (takeCase row_1_3_5_3_1 (capEnd (by decide)))

private lemma row_1_3_5 : certified 39686423007 35337399552 [19, 23, 47] := branch (takeCase row_1_3_5_1 (takeCase row_1_3_5_2 (takeCase row_1_3_5_3 (capEnd (by decide)))))

private lemma row_1_3_6_1_1 : certified 294830436519003 288353191587840 [47] := branch (takeCase (fun _ => quick 3021253924789463 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6_1_2 : certified 6781100039937069 6644138122836480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6_1 : certified 12818714631261 12014716316160 [23, 47] := branch (takeCase row_1_3_6_1_1 (takeCase row_1_3_6_1_2 (capEnd (by decide))))

private lemma row_1_3_6_2_1 : certified 5601778293861057 5493128299748352 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6_2 : certified 243555577993959 228880345822848 [23, 47] := branch (takeCase row_1_3_6_2_1 (capEnd (by decide)))

private lemma row_1_3_6 : certified 674669191119 600735815808 [19, 23, 47] := branch (takeCase row_1_3_6_1 (takeCase row_1_3_6_2 (capEnd (by decide))))

private lemma row_1_3_7_1_1 : certified 5012117420823051 4902004268236800 [47] := branch (takeCase (fun _ => quick 21068849304516199 (by decide)) (capEnd (by decide)))

private lemma row_1_3_7_1 : certified 217918148731437 204250177843200 [23, 47] := branch (takeCase row_1_3_7_1_1 (capEnd (by decide)))

private lemma row_1_3_7 : certified 11469376249023 10212508892160 [19, 23, 47] := branch (takeCase row_1_3_7_1 (capEnd (by decide)))

private lemma row_1_3 : certified 27951 23424 [17, 19, 23, 47] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (capEnd (by decide)))))))))

private lemma row_1_4_1_1_1 : certified 2284127769 2226355200 [47] := branch (takeCase (fun _ => quick 1615119221 (by decide)) (takeCase (fun _ => quick 1248545938843 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_1_2 : certified 52534938687 51298934400 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_1_3 : certified 1208303589801 1179968256000 [47] := branch (takeCase (fun _ => quick 6284233606949 (by decide)) (takeCase (fun _ => quick 329102162015467 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_1_4 : certified 27790982565423 27139362652800 [47] := branch (takeCase (fun _ => quick 249098170416163 (by decide)) (takeCase (fun _ => quick 4451535970148429 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_1_5 : certified 639192599004729 624205433779200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_1 : certified 99309903 92764800 [23, 47] := branch (takeCase row_1_4_1_1_1 (takeCase row_1_4_1_1_2 (takeCase row_1_4_1_1_3 (takeCase row_1_4_1_1_4 (takeCase row_1_4_1_1_5 (capEnd (by decide)))))))

private lemma row_1_4_1_2_1 : certified 43398427611 42412066560 [47] := branch (takeCase (fun _ => quick 626089217879 (by decide)) (takeCase (fun _ => quick 29633186425177 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2_2 : certified 998163835053 977244700320 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2_3 : certified 22957768206219 22478395276800 [47] := branch (takeCase (fun _ => quick 236274717463271 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2_4 : certified 528028668743037 517004858535840 [47] := branch (takeCase (fun _ => quick 7113910410000817 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_2 : certified 1886888157 1767169440 [23, 47] := branch (takeCase row_1_4_1_2_1 (takeCase row_1_4_1_2_2 (takeCase row_1_4_1_2_3 (takeCase row_1_4_1_2_4 (capEnd (by decide))))))

private lemma row_1_4_1_3_1 : certified 824570124609 805940582400 [47] := branch (takeCase (fun _ => quick 5406014268461 (by decide)) (takeCase (fun _ => quick 91866498379363 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3_2 : certified 18965112866007 18570214252800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3_3 : certified 436197595918161 427148508672000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_3 : certified 35850874983 33580857600 [23, 47] := branch (takeCase row_1_4_1_3_1 (takeCase row_1_4_1_3_2 (takeCase row_1_4_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_4_1 : certified 15666832367571 15312982383360 [47] := branch (takeCase (fun _ => quick 153110922121919 (by decide)) (takeCase (fun _ => quick 6236184522781297 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4_2 : certified 360337144454133 352836635749920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4_3 : certified 8287754322445059 8115880663180800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 681166624677 638040932640 [23, 47] := branch (takeCase row_1_4_1_4_1 (takeCase row_1_4_1_4_2 (takeCase row_1_4_1_4_3 (capEnd (by decide)))))

private lemma row_1_4_1_5_1 : certified 297669814983849 290946776601600 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_5_2 : certified 6846405744628527 6703898644195200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_5 : certified 12942165868863 12122782358400 [23, 47] := branch (takeCase row_1_4_1_5_1 (takeCase row_1_4_1_5_2 (capEnd (by decide))))

private lemma row_1_4_1_6_1 : certified 5655726484693131 5527988866748160 [47] := branch (takeCase (fun _ => quick 57996851466806759 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_6 : certified 245901151508397 230332869447840 [23, 47] := branch (takeCase row_1_4_1_6_1 (capEnd (by decide)))

private lemma row_1_4_1 : certified 5226837 4638240 [19, 23, 47] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase row_1_4_1_5 (takeCase row_1_4_1_6 (capEnd (by decide))))))))

private lemma row_1_4_2_1_1 : certified 38830172073 37971724800 [47] := branch (takeCase (fun _ => quick 245488824613 (by decide)) (takeCase (fun _ => quick 18799072518379 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_2_1_2 : certified 893093957679 874931825600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_1_3 : certified 20541161026617 20125014144000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_1_4 : certified 472446703612191 462876907467200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_1 : certified 1688268351 1582155200 [23, 47] := branch (takeCase row_1_4_2_1_1 (takeCase row_1_4_2_1_2 (takeCase row_1_4_2_1_3 (takeCase row_1_4_2_1_4 (capEnd (by decide))))))

private lemma row_1_4_2_2_1 : certified 737773269387 723361357440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2_2 : certified 16968785195901 16667451277680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2_3 : certified 390282059505723 383381519443200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_2 : certified 32077098669 30140056560 [23, 47] := branch (takeCase row_1_4_2_2_1 (takeCase row_1_4_2_2_2 (takeCase row_1_4_2_2_3 (capEnd (by decide)))))

private lemma row_1_4_2_3_1 : certified 14017692118353 13745764377600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3_2 : certified 322406918722119 316725320867200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_3_3 : certified 7415359130608737 7285255120128000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_3 : certified 609464874711 572740182400 [23, 47] := branch (takeCase row_1_4_2_3_1 (takeCase row_1_4_2_3_2 (takeCase row_1_4_2_3_3 (capEnd (by decide)))))

private lemma row_1_4_2_4_1 : certified 266336150248707 261171421760640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_4_2 : certified 6125731455720261 6017824843068080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_4 : certified 11579832619509 10882142573360 [23, 47] := branch (takeCase row_1_4_2_4_1 (takeCase row_1_4_2_4_2 (capEnd (by decide))))

private lemma row_1_4_2_5_1 : certified 5060386854725433 4962258912038400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_5 : certified 220016819770671 206760788001600 [23, 47] := branch (takeCase row_1_4_2_5_1 (capEnd (by decide)))

private lemma row_1_4_2 : certified 88856229 79107760 [19, 23, 47] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase row_1_4_2_4 (takeCase row_1_4_2_5 (capEnd (by decide)))))))

private lemma row_1_4_3_1_1 : certified 660112925241 645643008000 [47] := branch (takeCase (fun _ => quick 5054093816789 (by decide)) (takeCase (fun _ => quick 236985253392187 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_3_1_2 : certified 15182597280543 14876690976000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_1_3 : certified 349199737452489 342190794240000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_1_4 : certified 8031593961407247 7870415169312000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_1 : certified 28700561967 26901792000 [23, 47] := branch (takeCase row_1_4_3_1_1 (takeCase row_1_4_3_1_2 (takeCase row_1_4_3_1_3 (takeCase row_1_4_3_1_4 (capEnd (by decide))))))

private lemma row_1_4_3_2_1 : certified 12542145579579 12299499302400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2_2 : certified 288469348330317 283400963092800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_2_3 : certified 6634795011597291 6518734630272000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_2 : certified 545310677373 512479137600 [23, 47] := branch (takeCase row_1_4_3_2_1 (takeCase row_1_4_3_2_2 (takeCase row_1_4_3_2_3 (capEnd (by decide)))))

private lemma row_1_4_3_3_1 : certified 238300766012001 233722768896000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_3_2 : certified 5480917618276023 5385362133312000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_3 : certified 10360902870087 9738448704000 [23, 47] := branch (takeCase row_1_4_3_3_1 (takeCase row_1_4_3_3_2 (capEnd (by decide))))

private lemma row_1_4_3_4_1 : certified 4527714554228019 4440764891174400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_4 : certified 196857154531653 185031870465600 [23, 47] := branch (takeCase row_1_4_3_4_1 (capEnd (by decide)))

private lemma row_1_4_3 : certified 1510555893 1345089600 [19, 23, 47] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase row_1_4_3_3 (takeCase row_1_4_3_4 (capEnd (by decide))))))

private lemma row_1_4_4_1_1 : certified 11221919729097 10976054822400 [47] := branch (takeCase (fun _ => quick 40679366794117 (by decide)) (takeCase (fun _ => quick 3835867935644811 (by decide)) (capEnd (by decide))))

private lemma row_1_4_4_1_2 : certified 258104153769231 252906596532800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_1_3 : certified 5936395536692313 5817309055872000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_1 : certified 487909553439 457335617600 [23, 47] := branch (takeCase row_1_4_4_1_1 (takeCase row_1_4_4_1_2 (takeCase row_1_4_4_1_3 (capEnd (by decide)))))

private lemma row_1_4_4_2_1 : certified 213216474852843 209093844366720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_2_2 : certified 4903978921615389 4817870663949840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_2 : certified 9270281515341 8712243515280 [23, 47] := branch (takeCase row_1_4_4_2_1 (takeCase row_1_4_4_2_2 (capEnd (by decide))))

private lemma row_1_4_4_3_1 : certified 4051113022204017 3973331845708800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_3 : certified 176135348791479 165555493571200 [23, 47] := branch (takeCase row_1_4_4_3_1 (capEnd (by decide)))

private lemma row_1_4_4 : certified 25679450181 22866780880 [19, 23, 47] := branch (takeCase row_1_4_4_1 (takeCase row_1_4_4_2 (takeCase row_1_4_4_3 (capEnd (by decide)))))

private lemma row_1_4_5_1_1 : certified 190772635394649 186593055667200 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5_1_2 : certified 4387770614076927 4299414990998400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5_1 : certified 8294462408463 7774710652800 [23, 47] := branch (takeCase row_1_4_5_1_1 (takeCase row_1_4_5_1_2 (capEnd (by decide))))

private lemma row_1_4_5_2_1 : certified 3624680072498331 3554597710460160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5_2 : certified 157594785760797 148108237935840 [23, 47] := branch (takeCase row_1_4_5_2_1 (capEnd (by decide)))

private lemma row_1_4_5 : certified 436550653077 388735532640 [19, 23, 47] := branch (takeCase row_1_4_5_1 (takeCase row_1_4_5_2 (capEnd (by decide))))

private lemma row_1_4_6_1_1 : certified 3243134801709033 3172082070028800 [47] := branch (takeCase (fun _ => quick 49222219794618853 (by decide)) (capEnd (by decide)))

private lemma row_1_4_6_1 : certified 141005860943871 132170086251200 [23, 47] := branch (takeCase row_1_4_6_1_1 (capEnd (by decide)))

private lemma row_1_4_6 : certified 7421361102309 6608504312560 [19, 23, 47] := branch (takeCase row_1_4_6_1 (capEnd (by decide)))

private lemma row_1_4 : certified 307461 257680 [17, 19, 23, 47] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (capEnd (by decide))))))))

private lemma row_1_5_1_1_1 : certified 25125405459 24490045440 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (takeCase (fun _ => quick 4389 (by decide)) (capEnd (by decide))))))

private lemma row_1_5_1_1_2 : certified 577884325557 564291463680 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_1_3 : certified 13291339487811 12979724083200 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_1_4 : certified 305700808219653 298534674332160 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_1_5 : certified 7031118589052019 6866298530058240 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_1 : certified 1092408933 1020418560 [23, 47] := branch (takeCase row_1_5_1_1_1 (takeCase row_1_5_1_1_2 (takeCase row_1_5_1_1_3 (takeCase row_1_5_1_1_4 (takeCase row_1_5_1_1_5 (capEnd (by decide)))))))

private lemma row_1_5_1_2_1 : certified 477382703721 466535365632 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2_2 : certified 10979802185583 10749752383104 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2_3 : certified 252535450268409 247263743784960 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_2_4 : certified 5808315356173407 5687085546027648 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_2 : certified 20755769727 19438973568 [23, 47] := branch (takeCase row_1_5_1_2_1 (takeCase row_1_5_1_2_2 (takeCase row_1_5_1_2_3 (takeCase row_1_5_1_2_4 (capEnd (by decide))))))

private lemma row_1_5_1_3_1 : certified 9070271370699 8865396449280 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3_2 : certified 208616241526077 204273509852160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_3_3 : certified 4798173555099771 4698660118118400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_3 : certified 394359624813 369391518720 [23, 47] := branch (takeCase row_1_5_1_3_1 (takeCase row_1_5_1_3_2 (takeCase row_1_5_1_3_3 (capEnd (by decide)))))

private lemma row_1_5_1_4_1 : certified 172335156043281 168443757038592 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_4_2 : certified 3963708588995463 3881224901764224 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_4 : certified 7492832871447 7018489876608 [23, 47] := branch (takeCase row_1_5_1_4_1 (takeCase row_1_5_1_4_2 (capEnd (by decide))))

private lemma row_1_5_1_5_1 : certified 3274367964822339 3200432608235520 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_5 : certified 142363824557493 133351358676480 [23, 47] := branch (takeCase row_1_5_1_5_1 (capEnd (by decide)))

private lemma row_1_5_1 : certified 57495207 51020928 [19, 23, 47] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase row_1_5_1_4 (takeCase row_1_5_1_5 (capEnd (by decide)))))))

private lemma row_1_5_2_1_1 : certified 427131892803 417691330560 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 6783 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_2_1_2 : certified 9824033534469 9624304408320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_1_3 : certified 225952771292787 221376405196800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_1_4 : certified 5196913739734101 5091674723331840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_1 : certified 18570951861 17403805440 [23, 47] := branch (takeCase row_1_5_2_1_1 (takeCase row_1_5_2_1_2 (takeCase row_1_5_2_1_3 (takeCase row_1_5_2_1_4 (capEnd (by decide))))))

private lemma row_1_5_2_2_1 : certified 8115505963257 7957019847168 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2_2 : certified 186656637154911 183342998978496 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2_3 : certified 4293102654562953 4217220518999040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_2 : certified 352848085359 331542493632 [23, 47] := branch (takeCase row_1_5_2_2_1 (takeCase row_1_5_2_2_2 (takeCase row_1_5_2_2_3 (capEnd (by decide)))))

private lemma row_1_5_2_3_1 : certified 154194613301883 151204261662720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_3_2 : certified 3546476105943309 3483998195811840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_3 : certified 6704113621821 6300177569280 [23, 47] := branch (takeCase row_1_5_2_3_1 (takeCase row_1_5_2_3_2 (capEnd (by decide))))

private lemma row_1_5_2_4_1 : certified 2929697652735777 2872901856158208 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_4 : certified 127378158814599 119704244006592 [23, 47] := branch (takeCase row_1_5_2_4_1 (capEnd (by decide)))

private lemma row_1_5_2 : certified 977418519 870190272 [19, 23, 47] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase row_1_5_2_3 (takeCase row_1_5_2_4 (capEnd (by decide))))))

private lemma row_1_5_3_1_1 : certified 7261242177651 7102113177600 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_5_3_1_2 : certified 167008570085973 163644524467200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_3_1_3 : certified 3841197111977379 3764119984128000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_1 : certified 315706181637 295921382400 [23, 47] := branch (takeCase row_1_5_3_1_1 (takeCase row_1_5_3_1_2 (takeCase row_1_5_3_1_3 (capEnd (by decide)))))

private lemma row_1_5_3_2_1 : certified 137963601375369 135295256033280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_5_3_2_2 : certified 3173162831633487 3117428191100160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_2 : certified 5998417451103 5637302334720 [23, 47] := branch (takeCase row_1_5_3_2_1 (takeCase row_1_5_3_2_2 (capEnd (by decide))))

private lemma row_1_5_3_3_1 : certified 2621308426132011 2570964970291200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_3 : certified 113969931570957 107123540428800 [23, 47] := branch (takeCase row_1_5_3_3_1 (capEnd (by decide)))

private lemma row_1_5_3 : certified 16616114823 14796069120 [19, 23, 47] := branch (takeCase row_1_5_3_1 (takeCase row_1_5_3_2 (takeCase row_1_5_3_3 (capEnd (by decide)))))

private lemma row_1_5_4_1_1 : certified 123441117020067 120737284577280 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_5_4_1_2 : certified 2839145691461541 2781988265468160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4_1 : certified 5367005087829 5030720190720 [23, 47] := branch (takeCase row_1_5_4_1_1 (takeCase row_1_5_4_1_2 (capEnd (by decide))))

private lemma row_1_5_4_2_1 : certified 2345381223381273 2300045271197184 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4_2 : certified 101973096668751 95835219633216 [23, 47] := branch (takeCase row_1_5_4_2_1 (capEnd (by decide)))

private lemma row_1_5_4 : certified 282473951991 251536009536 [19, 23, 47] := branch (takeCase row_1_5_4_1 (takeCase row_1_5_4_2 (capEnd (by decide))))

private lemma row_1_5_5_1_1 : certified 2098498989341139 2052535198371840 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_5_5_1 : certified 91239086493093 85522299932160 [23, 47] := branch (takeCase row_1_5_5_1_1 (capEnd (by decide)))

private lemma row_1_5_5 : certified 4802057183847 4276114996608 [19, 23, 47] := branch (takeCase row_1_5_5_1 (capEnd (by decide)))

private lemma row_1_5 : certified 3382071 2834496 [17, 19, 23, 47] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (capEnd (by decide)))))))

private lemma row_1_6_1_1_1 : certified 276379460049 269390638080 [47] := branch (takeCase (fun _ => quick 2492623860701 (by decide)) (takeCase (fun _ => quick 78738027732403 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_6_1_1_2 : certified 6356727581127 6207209285760 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_1_3 : certified 146204734365921 142777038182400 [47] := branch (takeCase (fun _ => quick 857451178445069 (by decide)) (takeCase (fun _ => quick 46738738427185027 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_1_4 : certified 3362708890416183 3283883102805120 [47] := branch (takeCase (fun _ => quick 13646005361451643 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_1 : certified 12016498263 11224609920 [23, 47] := branch (takeCase row_1_6_1_1_1 (takeCase row_1_6_1_1_2 (takeCase row_1_6_1_1_3 (takeCase row_1_6_1_1_4 (capEnd (by decide))))))

private lemma row_1_6_1_2_1 : certified 5251209740931 5131891655424 [47] := branch (takeCase (fun _ => quick 63571268151887 (by decide)) (takeCase (fun _ => quick 116146809118177 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2_2 : certified 120777824041413 118247336893728 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2_3 : certified 2777889952952499 2719902577374720 [47] := branch (takeCase (fun _ => quick 267560605718111 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_2 : certified 228313466997 213828818976 [23, 47] := branch (takeCase row_1_6_1_2_1 (takeCase row_1_6_1_2_2 (takeCase row_1_6_1_2_3 (capEnd (by decide)))))

private lemma row_1_6_1_3_1 : certified 99772985077689 97519410984960 [47] := branch (takeCase (fun _ => quick 56804301577301 (by decide)) (takeCase (fun _ => quick 63799652197172923 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_3_2 : certified 2294778656786847 2247009761445120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_3 : certified 4337955872943 4063308791040 [23, 47] := branch (takeCase row_1_6_1_3_1 (takeCase row_1_6_1_3_2 (capEnd (by decide))))

private lemma row_1_6_1_4_1 : certified 1895686716476091 1852882278246144 [47] := branch (takeCase (fun _ => quick 16258939565690615 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_4 : certified 82421161585917 77203428260256 [23, 47] := branch (takeCase row_1_6_1_4_1 (capEnd (by decide)))

private lemma row_1_6_1 : certified 632447277 561230496 [19, 23, 47] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase row_1_6_1_3 (takeCase row_1_6_1_4 (capEnd (by decide))))))

private lemma row_1_6_2_1_1 : certified 4698450820833 4594606993920 [47] := branch (takeCase (fun _ => quick 1879176487693 (by decide)) (takeCase (fun _ => quick 818629502295939 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_1_2 : certified 108064368879159 105867402818240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_1_3 : certified 2485480484220657 2435141706777600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_1 : certified 204280470471 191441958080 [23, 47] := branch (takeCase row_1_6_2_1_1 (takeCase row_1_6_2_1_2 (takeCase row_1_6_2_1_3 (capEnd (by decide)))))

private lemma row_1_6_2_2_1 : certified 89270565595827 87527263234176 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_2_2 : certified 2053223008704021 2016774023687472 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_2 : certified 3881328938949 3646969301424 [23, 47] := branch (takeCase row_1_6_2_2_1 (takeCase row_1_6_2_2_2 (capEnd (by decide))))

private lemma row_1_6_2_3_1 : certified 1696140746320713 1663247731799040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_3 : certified 73745249840031 69301988824960 [23, 47] := branch (takeCase row_1_6_2_3_1 (capEnd (by decide)))

private lemma row_1_6_2 : certified 10751603709 9572097904 [19, 23, 47] := branch (takeCase row_1_6_2_1 (takeCase row_1_6_2_2 (takeCase row_1_6_2_3 (capEnd (by decide)))))

private lemma row_1_6_3_1_1 : certified 79873663954161 78123285043200 [47] := branch (takeCase (fun _ => quick 665114535317309 (by decide)) (takeCase (fun _ => quick 40740761778059347 (by decide)) (capEnd (by decide))))

private lemma row_1_6_3_1_2 : certified 1837094270945703 1800090692870400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3_1 : certified 3472767998007 3255136876800 [23, 47] := branch (takeCase row_1_6_3_1_1 (takeCase row_1_6_3_1_2 (capEnd (by decide))))

private lemma row_1_6_3_2_1 : certified 1517599615129059 1488248580072960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3_2 : certified 65982591962133 62010357503040 [23, 47] := branch (takeCase row_1_6_3_2_1 (capEnd (by decide)))

private lemma row_1_6_3 : certified 182777263053 162756843840 [19, 23, 47] := branch (takeCase row_1_6_3_1 (takeCase row_1_6_3_2 (capEnd (by decide))))

private lemma row_1_6_4_1_1 : certified 1357852287220737 1328110811880960 [47] := branch (takeCase (fun _ => quick 9408368790325357 (by decide)) (capEnd (by decide)))

private lemma row_1_6_4_1 : certified 59037055966119 55337950495040 [23, 47] := branch (takeCase row_1_6_4_1_1 (capEnd (by decide)))

private lemma row_1_6_4 : certified 3107213471901 2766897524752 [19, 23, 47] := branch (takeCase row_1_6_4_1 (capEnd (by decide)))

private lemma row_1_6 : certified 37202781 31179472 [17, 19, 23, 47] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (capEnd (by decide))))))

private lemma row_1_7_1_1_1 : certified 3040174060539 2963297157120 [47] := branch (takeCase (fun _ => quick 40163213821111 (by decide)) (takeCase (fun _ => quick 530927450626553 (by decide)) (takeCase (fun _ => quick 51 (by decide)) (capEnd (by decide)))))

private lemma row_1_7_1_1_2 : certified 69924003392397 68279305328640 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_1_3 : certified 1608252078025131 1570547493273600 [47] := branch (takeCase (fun _ => quick 8167707125355079 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_1 : certified 132181480893 123470714880 [23, 47] := branch (takeCase row_1_7_1_1_1 (takeCase row_1_7_1_1_2 (takeCase row_1_7_1_1_3 (capEnd (by decide)))))

private lemma row_1_7_1_2_1 : certified 57763307150241 56450810843136 [47] := branch (takeCase (fun _ => quick 92447627748685 (by decide)) (takeCase (fun _ => quick 42139894922860355 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_2_2 : certified 1328556064455543 1300720766510592 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_2 : certified 2511448136967 2352117118464 [23, 47] := branch (takeCase row_1_7_1_2_1 (takeCase row_1_7_1_2_2 (capEnd (by decide))))

private lemma row_1_7_1_3_1 : certified 1097502835854579 1072713570877440 [47] := branch (takeCase (fun _ => quick 6306270280331551 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_3 : certified 47717514602373 44696398786560 [23, 47] := branch (takeCase row_1_7_1_3_1 (capEnd (by decide)))

private lemma row_1_7_1 : certified 6956920047 6173535744 [19, 23, 47] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase row_1_7_1_3 (capEnd (by decide)))))

private lemma row_1_7_2_1_1 : certified 51682959029163 50540679290880 [47] := branch (takeCase (fun _ => quick 309615784476743 (by decide)) (takeCase (fun _ => quick 18186894333240169 (by decide)) (capEnd (by decide))))

private lemma row_1_7_2_1_2 : certified 1188708057670749 1164541485327360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2_1 : certified 2247085175181 2105861637120 [23, 47] := branch (takeCase row_1_7_2_1_1 (takeCase row_1_7_2_1_2 (capEnd (by decide))))

private lemma row_1_7_2_2_1 : certified 981976221554097 962799940491264 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2_2 : certified 42694618328439 40116664187136 [23, 47] := branch (takeCase row_1_7_2_2_1 (capEnd (by decide)))

private lemma row_1_7_2 : certified 118267640799 105293081856 [19, 23, 47] := branch (takeCase row_1_7_2_1 (takeCase row_1_7_2_2 (capEnd (by decide))))

private lemma row_1_7_3_1_1 : certified 878610303495771 859356175564800 [47] := branch (takeCase (fun _ => quick 347777820168919 (by decide)) (capEnd (by decide)))

private lemma row_1_7_3_1 : certified 38200447978077 35806507315200 [23, 47] := branch (takeCase row_1_7_3_1_1 (capEnd (by decide)))

private lemma row_1_7_3 : certified 2010549893583 1790325365760 [19, 23, 47] := branch (takeCase row_1_7_3_1 (capEnd (by decide)))

private lemma row_1_7 : certified 409230591 342974208 [17, 19, 23, 47] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (capEnd (by decide)))))

private lemma row_1_8_1_1_1 : certified 33441914665929 32596268866560 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide))))

private lemma row_1_8_1_1_2 : certified 769164037316367 751072361800320 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1_1 : certified 1453996289823 1358177869440 [23, 47] := branch (takeCase row_1_8_1_1_1 (takeCase row_1_8_1_1_2 (capEnd (by decide))))

private lemma row_1_8_1_2_1 : certified 635396378652651 620958921907968 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1_2 : certified 27625929506637 25873288412832 [23, 47] := branch (takeCase row_1_8_1_2_1 (capEnd (by decide)))

private lemma row_1_8_1 : certified 76526120517 67908893472 [19, 23, 47] := branch (takeCase row_1_8_1_1 (takeCase row_1_8_1_2 (capEnd (by decide))))

private lemma row_1_8_2_1_1 : certified 568512549320793 555947474557440 [47] := branch (takeCase (fun _ => quick 399 (by decide)) (capEnd (by decide)))

private lemma row_1_8_2_1 : certified 24717936926991 23164478106560 [23, 47] := branch (takeCase row_1_8_2_1_1 (capEnd (by decide)))

private lemma row_1_8_2 : certified 1300944048789 1158223905328 [19, 23, 47] := branch (takeCase row_1_8_2_1 (capEnd (by decide)))

private lemma row_1_8 : certified 4501536501 3772716304 [17, 19, 23, 47] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (capEnd (by decide))))

private lemma row_1_9_1_1_1 : certified 367861061325219 358558957670400 [47] := branch (takeCase (fun _ => quick 1792679862698671 (by decide)) (capEnd (by decide)))

private lemma row_1_9_1_1_2 : certified 8460804410480037 8261795982988800 [47] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_9_1_1 : certified 15993959188053 14939956569600 [23, 47] := branch (takeCase row_1_9_1_1_1 (takeCase row_1_9_1_1_2 (capEnd (by decide))))

private lemma row_1_9_1_2_1 : certified 6989360165179161 6830548143621120 [47] := branch (takeCase (fun _ => quick 75972975624412789 (by decide)) (capEnd (by decide)))

private lemma row_1_9_1_2 : certified 303885224573007 284606172650880 [23, 47] := branch (takeCase row_1_9_1_2_1 (capEnd (by decide)))

private lemma row_1_9_1 : certified 841787325687 746997828480 [19, 23, 47] := branch (takeCase row_1_9_1_1 (takeCase row_1_9_1_2 (capEnd (by decide))))

private lemma row_1_9_2_1_1 : certified 6253638042528723 6115422222489600 [47] := branch (takeCase (fun _ => quick 40845248620304063 (by decide)) (capEnd (by decide)))

private lemma row_1_9_2_1 : certified 271897306196901 254809259270400 [23, 47] := branch (takeCase row_1_9_2_1_1 (capEnd (by decide)))

private lemma row_1_9_2 : certified 14310384536679 12740462963520 [19, 23, 47] := branch (takeCase row_1_9_2_1 (capEnd (by decide)))

private lemma row_1_9 : certified 49516901511 41499879360 [17, 19, 23, 47] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1_1_1 : certified 4046471674577409 3944148534512640 [47] := branch (takeCase (fun _ => quick 54873288835512941 (by decide)) (capEnd (by decide)))

private lemma row_1_10_1_1 : certified 175933551068583 164339522271360 [23, 47] := branch (takeCase row_1_10_1_1_1 (capEnd (by decide)))

private lemma row_1_10_1 : certified 9259660582557 8216976113568 [19, 23, 47] := branch (takeCase row_1_10_1_1 (capEnd (by decide)))

private lemma row_1_10 : certified 544685916621 456498672976 [17, 19, 23, 47] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1 : certified 21 16 [11, 17, 19, 23, 47] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (capEnd (by decide))))))))))))

private lemma row_2_1_1_1_1 : certified 12012693 11819520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))))

private lemma row_2_1_1_1_2 : certified 276291939 272341440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_1_3 : certified 6354714597 6264345600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_1_4 : certified 146158435731 144080441280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_1_5 : certified 3361644021813 3313850641920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_1_6 : certified 77317812501699 76218565256640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_1_7 : certified 1778309687539077 1753027001395200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_1 : certified 522291 492480 [23, 47] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase row_2_1_1_1_3 (takeCase row_2_1_1_1_4 (takeCase row_2_1_1_1_5 (takeCase row_2_1_1_1_6 (takeCase row_2_1_1_1_7 (capEnd (by decide)))))))))

private lemma row_2_1_1_2_1 : certified 228241167 225161856 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2_2 : certified 5249546841 5188104432 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_2_3 : certified 120739577343 119335783680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_2_4 : certified 2777010278889 2744732406384 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_2_5 : certified 63871236414447 63128854728576 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_2_6 : certified 1469038437532281 1451963668138992 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_2 : certified 9923529 9381744 [23, 47] := branch (takeCase row_2_1_1_2_1 (takeCase row_2_1_1_2_2 (takeCase row_2_1_1_2_3 (takeCase row_2_1_1_2_4 (takeCase row_2_1_1_2_5 (takeCase row_2_1_1_2_6 (capEnd (by decide))))))))

private lemma row_2_1_1_3_1 : certified 4336582173 4278666240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3_2 : certified 99741389979 98587601280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3_3 : certified 2294051969517 2267693107200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3_4 : certified 52763195298891 52157119743360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_3_5 : certified 1213553491874493 1199613932375040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_3 : certified 188547051 178277760 [23, 47] := branch (takeCase row_2_1_1_3_1 (takeCase row_2_1_1_3_2 (takeCase row_2_1_1_3_3 (takeCase row_2_1_1_3_4 (takeCase row_2_1_1_3_5 (capEnd (by decide)))))))

private lemma row_2_1_1_4_1 : certified 82395061287 81295249536 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_4_2 : certified 1895086409601 1873178041392 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4_3 : certified 43586987420823 43086482254080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4_4 : certified 1002500710678929 990992479145904 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_4 : certified 3582393969 3387302064 [23, 47] := branch (takeCase row_2_1_1_4_1 (takeCase row_2_1_1_4_2 (takeCase row_2_1_1_4_3 (takeCase row_2_1_1_4_4 (capEnd (by decide))))))

private lemma row_2_1_1_5_1 : certified 1565506164453 1544610332160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_5_2 : certified 36006641782419 35590396403520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5_3 : certified 828152760995637 818643476044800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_5 : certified 68065485411 64358763840 [23, 47] := branch (takeCase row_2_1_1_5_1 (takeCase row_2_1_1_5_2 (takeCase row_2_1_1_5_3 (capEnd (by decide)))))

private lemma row_2_1_1_6_1 : certified 29744617124607 29347596902016 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6_2 : certified 684126193865961 676217545283952 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 1293244222809 1222816537584 [23, 47] := branch (takeCase row_2_1_1_6_1 (takeCase row_2_1_1_6_2 (capEnd (by decide))))

private lemma row_2_1_1_7_1 : certified 565147725367533 557604341729280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_7 : certified 24571640233371 23233514238720 [23, 47] := branch (takeCase row_2_1_1_7_1 (capEnd (by decide)))

private lemma row_2_1_1 : certified 27489 24624 [19, 23, 47] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase row_2_1_1_7 (capEnd (by decide)))))))))

private lemma row_2_1_2_1_1 : certified 204215781 201588480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_2_1_2 : certified 4696962963 4644934560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_1_3 : certified 108030148149 106841894400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_1_4 : certified 2484693407427 2457371970720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_1_5 : certified 57147948370821 56519563726080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_1_6 : certified 1314402812528883 1299949974099360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_1 : certified 8878947 8399520 [23, 47] := branch (takeCase row_2_1_2_1_1 (takeCase row_2_1_2_1_2 (takeCase row_2_1_2_1_3 (takeCase row_2_1_2_1_4 (takeCase row_2_1_2_1_5 (takeCase row_2_1_2_1_6 (capEnd (by decide))))))))

private lemma row_2_1_2_2_1 : certified 3880099839 3840260544 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2_2 : certified 89242296297 88486003368 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2_3 : certified 2052572814831 2035338088320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2_4 : certified 47209174741113 46812936042216 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_2_5 : certified 1085811019045599 1076697688981824 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_2 : certified 168699993 160010856 [23, 47] := branch (takeCase row_2_1_2_2_1 (takeCase row_2_1_2_2_2 (takeCase row_2_1_2_2_3 (takeCase row_2_1_2_2_4 (takeCase row_2_1_2_2_5 (capEnd (by decide)))))))

private lemma row_2_1_2_3_1 : certified 73721896941 72975029760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_3_2 : certified 1695603629643 1681466310720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3_3 : certified 38998883481789 38676765772800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3_4 : certified 896974320081147 889568653400640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_3 : certified 3205299867 3040626240 [23, 47] := branch (takeCase row_2_1_2_3_1 (takeCase row_2_1_2_3_2 (takeCase row_2_1_2_3_3 (takeCase row_2_1_2_3_4 (capEnd (by decide))))))

private lemma row_2_1_2_4_1 : certified 1400716041879 1386535644864 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4_2 : certified 32216468963217 31948092150408 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4_3 : certified 740978786153991 734863891777920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_4 : certified 60900697473 57772318536 [23, 47] := branch (takeCase row_2_1_2_4_1 (takeCase row_2_1_2_4_2 (takeCase row_2_1_2_4_3 (capEnd (by decide)))))

private lemma row_2_1_2_5_1 : certified 26613604795701 26344187331840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5_2 : certified 612112910301123 607013983104480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 1157113251987 1097674472160 [23, 47] := branch (takeCase row_2_1_2_5_1 (takeCase row_2_1_2_5_2 (capEnd (by decide))))

private lemma row_2_1_2_6_1 : certified 505658491118319 500539569384384 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_6 : certified 21985151787753 20855815391016 [23, 47] := branch (takeCase row_2_1_2_6_1 (capEnd (by decide)))

private lemma row_2_1_2 : certified 467313 419976 [19, 23, 47] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase row_2_1_2_6 (capEnd (by decide))))))))

private lemma row_2_1_3_1_1 : certified 3471668277 3427660800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_1_2 : certified 79848370371 78979017600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_1_3 : certified 1836512518533 1816660224000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_1_4 : certified 42239787926259 41783327971200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_1_5 : certified 971515122303957 961016686156800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_1 : certified 150942099 142819200 [23, 47] := branch (takeCase row_2_1_3_1_1 (takeCase row_2_1_3_1_2 (takeCase row_2_1_3_1_3 (takeCase row_2_1_3_1_4 (takeCase row_2_1_3_1_5 (capEnd (by decide)))))))

private lemma row_2_1_3_2_1 : certified 65961697263 65296938240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2_2 : certified 1517119037049 1504550285280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2_3 : certified 34893737852127 34607377267200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2_4 : certified 802555970598921 795972397851360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_2 : certified 2867899881 2720705760 [23, 47] := branch (takeCase row_2_1_3_2_1 (takeCase row_2_1_3_2_2 (takeCase row_2_1_3_2_3 (takeCase row_2_1_3_2_4 (capEnd (by decide))))))

private lemma row_2_1_3_3_1 : certified 1253272247997 1240813209600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3_2 : certified 28825261703931 28590404371200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3_3 : certified 662981019190413 657631001088000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_3 : certified 54490097739 51700550400 [23, 47] := branch (takeCase row_2_1_3_3_1 (takeCase row_2_1_3_3_2 (takeCase row_2_1_3_3_3 (capEnd (by decide)))))

private lemma row_2_1_3_4_1 : certified 23812172711943 23575622365440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4_2 : certified 547679972374689 543221632003680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 1035311857041 982317598560 [23, 47] := branch (takeCase row_2_1_3_4_1 (takeCase row_2_1_3_4_2 (capEnd (by decide))))

private lemma row_2_1_3_5_1 : certified 452431281526917 447936996326400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_5 : certified 19670925283779 18664041513600 [23, 47] := branch (takeCase row_2_1_3_5_1 (capEnd (by decide)))

private lemma row_2_1_3_6_1 : certified 8596194349011423 8510803101584640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_6 : certified 373747580391801 354616795899360 [23, 47] := branch (takeCase row_2_1_3_6_1 (capEnd (by decide)))

private lemma row_2_1_3 : certified 7944321 7140960 [19, 23, 47] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase row_2_1_3_5 (takeCase row_2_1_3_6 (capEnd (by decide))))))))

private lemma row_2_1_4_1_1 : certified 59018360709 58270890240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_4_1_2 : certified 1357422296307 1342658429280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_1_3 : certified 31220712815061 30883571827200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_1_4 : certified 718076394746403 710324579979360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_1 : certified 2566015683 2427953760 [23, 47] := branch (takeCase row_2_1_4_1_1 (takeCase row_2_1_4_1_2 (takeCase row_2_1_4_1_3 (takeCase row_2_1_4_1_4 (capEnd (by decide))))))

private lemma row_2_1_4_2_1 : certified 1121348853471 1110060459072 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2_2 : certified 25791023629833 25577643077784 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2_3 : certified 593193543486159 588332043308160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_2 : certified 48754297977 46252519128 [23, 47] := branch (takeCase row_2_1_4_2_1 (takeCase row_2_1_4_2_2 (takeCase row_2_1_4_2_3 (capEnd (by decide)))))

private lemma row_2_1_4_3_1 : certified 21305628215949 21094062266880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3_2 : certified 490029448966827 486042351399360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_3 : certified 926331661563 878919261120 [23, 47] := branch (takeCase row_2_1_4_3_1 (takeCase row_2_1_4_3_2 (capEnd (by decide))))

private lemma row_2_1_4_4_1 : certified 404806936103031 400790096615232 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_4 : certified 17600301569697 16699587358968 [23, 47] := branch (takeCase row_2_1_4_4_1 (capEnd (by decide)))

private lemma row_2_1_4_5_1 : certified 7691331785957589 7615014749233920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_5 : certified 334405729824243 317292281218080 [23, 47] := branch (takeCase row_2_1_4_5_1 (capEnd (by decide)))

private lemma row_2_1_4 : certified 135053457 121397688 [19, 23, 47] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase row_2_1_4_4 (takeCase row_2_1_4_5 (capEnd (by decide)))))))

private lemma row_2_1_5_1_1 : certified 1003312132053 990605790720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_5_1_2 : certified 23076179037219 22825208427840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_1_3 : certified 530752117856037 525021069081600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_1 : certified 43622266611 41275241280 [23, 47] := branch (takeCase row_2_1_5_1_1 (takeCase row_2_1_5_1_2 (takeCase row_2_1_5_1_3 (capEnd (by decide)))))

private lemma row_2_1_5_2_1 : certified 19062930509007 18871040313216 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2_2 : certified 438447401707161 434820220550352 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_2 : certified 828823065609 786293346384 [23, 47] := branch (takeCase row_2_1_5_2_1 (takeCase row_2_1_5_2_2 (capEnd (by decide))))

private lemma row_2_1_5_3_1 : certified 362195679671133 358599296240640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_3_2 : certified 8330500632436059 8262725450878080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_3 : certified 15747638246571 14941637343360 [23, 47] := branch (takeCase row_2_1_5_3_1 (takeCase row_2_1_5_3_2 (capEnd (by decide))))

private lemma row_2_1_5_4_1 : certified 6881717913751527 6813436158861696 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_4 : certified 299205126684849 283893173285904 [23, 47] := branch (takeCase row_2_1_5_4_1 (capEnd (by decide)))

private lemma row_2_1_5 : certified 2295908769 2063762064 [19, 23, 47] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase row_2_1_5_3 (takeCase row_2_1_5_4 (capEnd (by decide))))))

private lemma row_2_1_6_1_1 : certified 17056306244901 16840299098880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_6_1_2 : certified 392295043632723 388028558403360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_1 : certified 741578532387 701679129120 [23, 47] := branch (takeCase row_2_1_6_1_1 (takeCase row_2_1_6_1_2 (capEnd (by decide))))

private lemma row_2_1_6_2_1 : certified 324069818653119 320807697833664 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_2_2 : certified 7453605829021737 7391944037584008 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_2 : certified 14089992115353 13366987409736 [23, 47] := branch (takeCase row_2_1_6_2_1 (takeCase row_2_1_6_2_2 (capEnd (by decide))))

private lemma row_2_1_6_3_1 : certified 6157326554409261 6096188273794560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_3 : certified 267709850191707 254007844741440 [23, 47] := branch (takeCase row_2_1_6_3_1 (capEnd (by decide)))

private lemma row_2_1_6 : certified 39030449073 35083956456 [19, 23, 47] := branch (takeCase row_2_1_6_1 (takeCase row_2_1_6_2 (takeCase row_2_1_6_3 (capEnd (by decide)))))

private lemma row_2_1_7_1_1 : certified 289957206163317 286285085337600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7_1_2 : certified 6669015741756291 6596485507987200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7_1 : certified 12606835050579 11928545222400 [23, 47] := branch (takeCase row_2_1_7_1_1 (takeCase row_2_1_7_1_2 (capEnd (by decide))))

private lemma row_2_1_7_2_1 : certified 5509186917103023 5453730875681280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7_2 : certified 239529865961001 227238786486720 [23, 47] := branch (takeCase row_2_1_7_2_1 (capEnd (by decide)))

private lemma row_2_1_7 : certified 663517634241 596427261120 [19, 23, 47] := branch (takeCase row_2_1_7_1 (takeCase row_2_1_7_2 (capEnd (by decide))))

private lemma row_2_1_8_1_1 : certified 4929272504776389 4866846451395840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_8_1 : certified 214316195859843 202785268808160 [23, 47] := branch (takeCase row_2_1_8_1_1 (capEnd (by decide)))

private lemma row_2_1_8 : certified 11279799782097 10139263440408 [19, 23, 47] := branch (takeCase row_2_1_8_1 (capEnd (by decide)))

private lemma row_2_1 : certified 1617 1368 [17, 19, 23, 47] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (capEnd (by decide))))))))))

private lemma row_2_2_1_1_1 : certified 132139623 130999680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_1_2 : certified 3039211329 3018450960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_1_3 : certified 69901860567 69429830400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_1_4 : certified 1607742793041 1596891557520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_1_5 : certified 36978084239943 36728511281280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_1_6 : certified 850495937518689 844755764927760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_1 : certified 5745201 5458320 [23, 47] := branch (takeCase row_2_2_1_1_1 (takeCase row_2_2_1_1_2 (takeCase row_2_2_1_1_3 (takeCase row_2_2_1_1_4 (takeCase row_2_2_1_1_5 (takeCase row_2_2_1_1_6 (capEnd (by decide))))))))

private lemma row_2_2_1_2_1 : certified 2510652837 2495543904 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2_2 : certified 57745015251 57501490788 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2_3 : certified 1328135350773 1322638269120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2_4 : certified 30547113067779 30420784170756 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_2_5 : certified 702583600558917 699678139908384 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_2 : certified 109158819 103980996 [23, 47] := branch (takeCase row_2_2_1_2_1 (takeCase row_2_2_1_2_2 (takeCase row_2_2_1_2_3 (takeCase row_2_2_1_2_4 (takeCase row_2_2_1_2_5 (capEnd (by decide)))))))

private lemma row_2_2_1_3_1 : certified 47702403903 47421884160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3_2 : certified 1097155289769 1092679247520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3_3 : certified 25234571664687 25133598604800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3_4 : certified 580395148287801 578074743822240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_3 : certified 2074017561 1975911840 [23, 47] := branch (takeCase row_2_2_1_3_1 (takeCase row_2_2_1_3_2 (takeCase row_2_2_1_3_3 (takeCase row_2_2_1_3_4 (capEnd (by decide))))))

private lemma row_2_2_1_4_1 : certified 906345674157 901022349024 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4_2 : certified 20845950505611 20761056625428 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4_3 : certified 479456861629053 477541844982720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_4 : certified 39406333659 37542597876 [23, 47] := branch (takeCase row_2_2_1_4_1 (takeCase row_2_2_1_4_2 (takeCase row_2_2_1_4_3 (capEnd (by decide)))))

private lemma row_2_2_1_5_1 : certified 17220567808983 17119431181440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5_2 : certified 396073059606609 394460226805680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 748720339521 713309632560 [23, 47] := branch (takeCase row_2_2_1_5_1 (takeCase row_2_2_1_5_2 (capEnd (by decide))))

private lemma row_2_2_1_6_1 : certified 327190788370677 325269198997344 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_6_2 : certified 7525388132525571 7494744460230468 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_6 : certified 14225686450899 13552883291556 [23, 47] := branch (takeCase row_2_2_1_6_1 (takeCase row_2_2_1_6_2 (capEnd (by decide))))

private lemma row_2_2_1_7_1 : certified 6216624979042863 6180114787499520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_7 : certified 270288042567081 257504782812480 [23, 47] := branch (takeCase row_2_2_1_7_1 (capEnd (by decide)))

private lemma row_2_2_1 : certified 302379 272916 [19, 23, 47] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase row_2_2_1_6 (takeCase row_2_2_1_7 (capEnd (by decide)))))))))

private lemma row_2_2_2_1_1 : certified 2246373591 2234272320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_1_2 : certified 51666592593 51481358040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_1_3 : certified 1188331629639 1184164329600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_1_4 : certified 27331627481697 27235872675480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_1_5 : certified 628627432079031 626425164630720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_1 : certified 97668417 93094680 [23, 47] := branch (takeCase row_2_2_2_1_1 (takeCase row_2_2_2_1_2 (takeCase row_2_2_2_1_3 (takeCase row_2_2_2_1_4 (takeCase row_2_2_2_1_5 (capEnd (by decide)))))))

private lemma row_2_2_2_2_1 : certified 42681098229 42562887696 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2_2 : certified 981665259267 980719870662 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2_3 : certified 22578300963141 22558330478880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2_4 : certified 519300922152243 518843374467894 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_2 : certified 1855699923 1773453654 [23, 47] := branch (takeCase row_2_2_2_2_1 (takeCase row_2_2_2_2_2 (takeCase row_2_2_2_2_3 (takeCase row_2_2_2_2_4 (capEnd (by decide))))))

private lemma row_2_2_2_3_1 : certified 810940866351 808806579840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3_2 : certified 18651639926073 18636251610480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3_3 : certified 428987718299679 428667487315200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 35258298537 33700274160 [23, 47] := branch (takeCase row_2_2_2_3_1 (takeCase row_2_2_2_3_2 (takeCase row_2_2_2_3_3 (capEnd (by decide)))))

private lemma row_2_2_2_4_1 : certified 15407876460669 15367436730576 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4_2 : certified 354381158595387 354091354667022 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4_3 : certified 8150766647693901 8144741467205280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 669907672203 640309863774 [23, 47] := branch (takeCase row_2_2_2_4_1 (takeCase row_2_2_2_4_2 (takeCase row_2_2_2_4_3 (capEnd (by decide)))))

private lemma row_2_2_2_5_1 : certified 292749652752711 291981409594560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_5_2 : certified 6733242013312353 6727738312741320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_5 : certified 12728245771857 12165892066440 [23, 47] := branch (takeCase row_2_2_2_5_1 (takeCase row_2_2_2_5_2 (capEnd (by decide))))

private lemma row_2_2_2_6_1 : certified 5562243402301509 5547646894010256 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_6 : certified 241836669665283 231151953917094 [23, 47] := branch (takeCase row_2_2_2_6_1 (capEnd (by decide)))

private lemma row_2_2_2 : certified 5140443 4654734 [19, 23, 47] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase row_2_2_2_5 (takeCase row_2_2_2_6 (capEnd (by decide))))))))

private lemma row_2_2_3_1_1 : certified 38188351047 37989907200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_3_1_2 : certified 878332074081 875350778400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_1_3 : certified 20201637703863 20134650816000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_1_4 : certified 464637667188849 463098551680800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_1 : certified 1660363089 1582912800 [23, 47] := branch (takeCase row_2_2_3_1_1 (takeCase row_2_2_3_1_2 (takeCase row_2_2_3_1_3 (takeCase row_2_2_3_1_4 (capEnd (by decide))))))

private lemma row_2_2_3_2_1 : certified 725578669893 723707732160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2_2 : certified 16688309407539 16675432328520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2_3 : certified 383831116373397 383565098044800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_2_4 : certified 8828115676588131 8822027409519240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_2 : certified 31546898691 30154488840 [23, 47] := branch (takeCase row_2_2_3_2_1 (takeCase row_2_2_3_2_2 (takeCase row_2_2_3_2_3 (takeCase row_2_2_3_2_4 (capEnd (by decide))))))

private lemma row_2_2_3_3_1 : certified 13785994727967 13752346406400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3_2 : certified 317077878743241 316876981780800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_3_3 : certified 7292791211094543 7288743595392000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_3 : certified 599391075129 573014433600 [23, 47] := branch (takeCase row_2_2_3_3_1 (takeCase row_2_2_3_3_2 (takeCase row_2_2_3_3_3 (capEnd (by decide)))))

private lemma row_2_2_3_4_1 : certified 261933899831373 261296481216960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_4_2 : certified 6024479696121579 6020706421374120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_4 : certified 11388430427451 10887353384040 [23, 47] := branch (takeCase row_2_2_3_4_1 (takeCase row_2_2_3_4_2 (capEnd (by decide))))

private lemma row_2_2_3_5_1 : certified 4976744096796087 4964635042617600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_5 : certified 216380178121569 206859793442400 [23, 47] := branch (takeCase row_2_2_3_5_1 (capEnd (by decide)))

private lemma row_2_2_3 : certified 87387531 79145640 [19, 23, 47] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase row_2_2_3_4 (takeCase row_2_2_3_5 (capEnd (by decide)))))))

private lemma row_2_2_4_1_1 : certified 649201967799 645835700160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_4_1_2 : certified 14931645259377 14881130924520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_1_3 : certified 343427840965671 342292921084800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_1_4 : certified 7898840342210433 7872764094771240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_1 : certified 28226172513 26909820840 [23, 47] := branch (takeCase row_2_2_4_1_1 (takeCase row_2_2_4_1_2 (takeCase row_2_2_4_1_3 (takeCase row_2_2_4_1_4 (capEnd (by decide))))))

private lemma row_2_2_4_2_1 : certified 12334837388181 12303170088048 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2_2 : certified 283701259928163 283485544112106 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_2_3 : certified 6525128978347749 6520680146665440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_2 : certified 536297277747 512632087002 [23, 47] := branch (takeCase row_2_2_4_2_1 (takeCase row_2_2_4_2_2 (takeCase row_2_2_4_2_3 (capEnd (by decide)))))

private lemma row_2_2_4_3_1 : certified 234361910375439 233792523457920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_3_2 : certified 5390323938635097 5386969394676240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_3 : certified 10189648277193 9741355144080 [23, 47] := branch (takeCase row_2_2_4_3_1 (takeCase row_2_2_4_3_2 (capEnd (by decide))))

private lemma row_2_2_4_4_1 : certified 4452876297133341 4442090237485488 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_4 : certified 193603317266667 185087093228562 [23, 47] := branch (takeCase row_2_2_4_4_1 (capEnd (by decide)))

private lemma row_2_2_4 : certified 1485588027 1345491042 [19, 23, 47] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase row_2_2_4_3 (takeCase row_2_2_4_4 (capEnd (by decide))))))

private lemma row_2_2_5_1_1 : certified 11036433452583 10979214180480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_5_1_2 : certified 253837969409409 252979393408560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_1_3 : certified 5838273296416407 5818983515654400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_1 : certified 479844932721 457467257520 [23, 47] := branch (takeCase row_2_2_5_1_1 (takeCase row_2_2_5_1_2 (takeCase row_2_2_5_1_3 (capEnd (by decide)))))

private lemma row_2_2_5_2_1 : certified 209692235599077 209154030138144 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_2_2 : certified 4822921418778771 4819257444433068 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_2 : certified 9117053721699 8714751255756 [23, 47] := branch (takeCase row_2_2_5_2_1 (takeCase row_2_2_5_2_2 (capEnd (by decide))))

private lemma row_2_2_5_3_1 : certified 3984152476382463 3974475533333760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_3 : certified 173224020712281 165603147222240 [23, 47] := branch (takeCase row_2_2_5_3_1 (capEnd (by decide)))

private lemma row_2_2_5 : certified 25254996459 22873362876 [19, 23, 47] := branch (takeCase row_2_2_5_1 (takeCase row_2_2_5_2 (takeCase row_2_2_5_3 (capEnd (by decide)))))

private lemma row_2_2_6_1_1 : certified 187619368693911 186646648345920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_6_1_2 : certified 4315245479959953 4300649855637240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6_1 : certified 8157363856257 7776943681080 [23, 47] := branch (takeCase row_2_2_6_1_1 (takeCase row_2_2_6_1_2 (capEnd (by decide))))

private lemma row_2_2_6_2_1 : certified 3564768005184309 3555618650989776 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6_2 : certified 154989913268883 148150777124574 [23, 47] := branch (takeCase row_2_2_6_2_1 (capEnd (by decide)))

private lemma row_2_2_6 : certified 429334939803 388847184054 [19, 23, 47] := branch (takeCase row_2_2_6_1 (takeCase row_2_2_6_2 (capEnd (by decide))))

private lemma row_2_2_7_1_1 : certified 3189529267796487 3172993029158400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_7_1 : certified 138675185556369 132208042881600 [23, 47] := branch (takeCase row_2_2_7_1_1 (capEnd (by decide)))

private lemma row_2_2_7 : certified 7298693976651 6610402144080 [19, 23, 47] := branch (takeCase row_2_2_7_1 (capEnd (by decide)))

private lemma row_2_2 : certified 17787 15162 [17, 19, 23, 47] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (capEnd (by decide)))))))))

private lemma row_2_3_1_1_1 : certified 1453535853 1441981440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_2_3_1_1_2 : certified 33431324619 33225655680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_1_3 : certified 768920466237 764250163200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_1_4 : certified 17685170723451 17577813836160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_1_5 : certified 406758926639373 404289778314240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_1 : certified 63197211 60082560 [23, 47] := branch (takeCase row_2_3_1_1_1 (takeCase row_2_3_1_1_2 (takeCase row_2_3_1_1_3 (takeCase row_2_3_1_1_4 (takeCase row_2_3_1_1_5 (capEnd (by decide)))))))

private lemma row_2_3_1_2_1 : certified 27617181207 27469746432 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2_2 : certified 635195167761 632948740704 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2_3 : certified 14609488858503 14558965608960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2_4 : certified 336018243745569 334857353578848 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_2_5 : certified 7728419606148087 7701720276886272 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_2 : certified 1200747009 1144572768 [23, 47] := branch (takeCase row_2_3_1_2_1 (takeCase row_2_3_1_2_2 (takeCase row_2_3_1_2_3 (takeCase row_2_3_1_2_4 (takeCase row_2_3_1_2_5 (capEnd (by decide)))))))

private lemma row_2_3_1_3_1 : certified 524726442933 521997281280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3_2 : certified 12068708187459 12027687356160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3_3 : certified 277580288311557 276658559078400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_3_4 : certified 6384346631165811 6363168608689920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 22814193171 21749886720 [23, 47] := branch (takeCase row_2_3_1_3_1 (takeCase row_2_3_1_3_2 (takeCase row_2_3_1_3_3 (takeCase row_2_3_1_3_4 (capEnd (by decide))))))

private lemma row_2_3_1_4_1 : certified 9969802415727 9918020443392 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4_2 : certified 229305455561721 228527721049824 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_4_3 : certified 5274025477919583 5256550834997760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_4 : certified 433469670249 413250851808 [23, 47] := branch (takeCase row_2_3_1_4_1 (takeCase row_2_3_1_4_2 (takeCase row_2_3_1_4_3 (capEnd (by decide)))))

private lemma row_2_3_1_5_1 : certified 189426245898813 188442460523520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_5_2 : certified 4356803655672699 4342028361229440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_5 : certified 8235923734731 7851769188480 [23, 47] := branch (takeCase row_2_3_1_5_1 (takeCase row_2_3_1_5_2 (capEnd (by decide))))

private lemma row_2_3_1_6_1 : certified 3599098672077447 3580406822045952 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_6 : certified 156482550959889 149183617585248 [23, 47] := branch (takeCase row_2_3_1_6_1 (capEnd (by decide)))

private lemma row_2_3_1 : certified 3326169 3004128 [19, 23, 47] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase row_2_3_1_5 (takeCase row_2_3_1_6 (capEnd (by decide))))))))

private lemma row_2_3_2_1_1 : certified 24710109501 24593794560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_2_1_2 : certified 568332518523 566682016320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_1_3 : certified 13071647926029 13034711116800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_1_4 : certified 300647902298667 299799380427840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_1_5 : certified 6914901752869341 6895386774581760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_1 : certified 1074352587 1024741440 [23, 47] := branch (takeCase row_2_3_2_1_1 (takeCase row_2_3_2_1_2 (takeCase row_2_3_2_1_3 (takeCase row_2_3_2_1_4 (takeCase row_2_3_2_1_5 (capEnd (by decide)))))))

private lemma row_2_3_2_2_1 : certified 469492080519 468511786368 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2_2 : certified 10798317851937 10795292410896 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2_3 : certified 248361310594551 248311246775040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_2_4 : certified 5712310143674673 5711178197150352 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_2 : certified 20412699153 19521324432 [23, 47] := branch (takeCase row_2_3_2_2_1 (takeCase row_2_3_2_2_2 (takeCase row_2_3_2_2_3 (takeCase row_2_3_2_2_4 (capEnd (by decide))))))

private lemma row_2_3_2_3_1 : certified 8920349529861 8902953630720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3_2 : certified 205168039186803 205138889907840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_3_3 : certified 4718864901296469 4718565424281600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_3 : certified 387841283907 370956401280 [23, 47] := branch (takeCase row_2_3_2_3_1 (takeCase row_2_3_2_3_2 (takeCase row_2_3_2_3_3 (capEnd (by decide)))))

private lemma row_2_3_2_4_1 : certified 169486641067359 169157348673408 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_4_2 : certified 3898192744549257 3897667242349776 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_4 : certified 7368984394233 7048222861392 [23, 47] := branch (takeCase row_2_3_2_4_1 (takeCase row_2_3_2_4_2 (capEnd (by decide))))

private lemma row_2_3_2_5_1 : certified 3220246180279821 3213990854484480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_5 : certified 140010703490427 133916285603520 [23, 47] := branch (takeCase row_2_3_2_5_1 (capEnd (by decide)))

private lemma row_2_3_2 : certified 56544873 51237072 [19, 23, 47] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase row_2_3_2_4 (takeCase row_2_3_2_5 (capEnd (by decide)))))))

private lemma row_2_3_3_1_1 : certified 420071861517 418174617600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_3_1_2 : certified 9661652814891 9635440147200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_1_3 : certified 222218014742493 221632547328000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_1_4 : certified 5111014339077339 5097566012486400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_1 : certified 18263993979 17423942400 [23, 47] := branch (takeCase row_2_3_3_1_1 (takeCase row_2_3_3_1_2 (takeCase row_2_3_3_1_3 (takeCase row_2_3_3_1_4 (capEnd (by decide))))))

private lemma row_2_3_3_2_1 : certified 7981365368823 7966226465280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2_2 : certified 183571403482929 183555134804160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2_3 : certified 4222142280107367 4222100026598400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_2 : certified 347015885601 331926102720 [23, 47] := branch (takeCase row_2_3_3_2_1 (takeCase row_2_3_3_2_2 (takeCase row_2_3_3_2_3 (capEnd (by decide)))))

private lemma row_2_3_3_3_1 : certified 151645942007637 151379211571200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_3_2 : certified 3487856666175651 3488029333286400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_3 : certified 6593301826419 6307467148800 [23, 47] := branch (takeCase row_2_3_3_3_1 (takeCase row_2_3_3_3_2 (capEnd (by decide))))

private lemma row_2_3_3_4_1 : certified 2881272898145103 2876225928583680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_4 : certified 125272734701961 119842747024320 [23, 47] := branch (takeCase row_2_3_3_4_1 (capEnd (by decide)))

private lemma row_2_3_3 : certified 961262841 871197120 [19, 23, 47] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase row_2_3_3_3 (takeCase row_2_3_3_4 (capEnd (by decide))))))

private lemma row_2_3_4_1_1 : certified 7141221645789 7109048609280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_4_1_2 : certified 164248097853147 163804328372160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_4_1_3 : certified 3777706250622381 3767795762918400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_1 : certified 310487897643 296210358720 [23, 47] := branch (takeCase row_2_3_4_1_1 (takeCase row_2_3_4_1_2 (takeCase row_2_3_4_1_3 (capEnd (by decide)))))

private lemma row_2_3_4_2_1 : certified 135683211269991 135427376006784 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_4_2_2 : certified 3120713859209793 3120472455489648 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_2 : certified 5899270055217 5642807333616 [23, 47] := branch (takeCase row_2_3_4_2_1 (takeCase row_2_3_4_2_2 (capEnd (by decide))))

private lemma row_2_3_4_3_1 : certified 2577981014129829 2573475596559360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_3 : certified 112086131049123 107228149856640 [23, 47] := branch (takeCase row_2_3_4_3_1 (capEnd (by decide)))

private lemma row_2_3_4 : certified 16341468297 14810517936 [19, 23, 47] := branch (takeCase row_2_3_4_1 (takeCase row_2_3_4_2 (takeCase row_2_3_4_3 (capEnd (by decide)))))

private lemma row_2_3_5_1_1 : certified 121400767978413 120853906467840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_5_1_2 : certified 2792217663503499 2784675428196480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5_1 : certified 5278294259931 5035579436160 [23, 47] := branch (takeCase row_2_3_5_1_1 (takeCase row_2_3_5_1_2 (capEnd (by decide))))

private lemma row_2_3_5_2_1 : certified 2306614591589847 2302266918212352 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5_2 : certified 100287590938689 95927788258848 [23, 47] := branch (takeCase row_2_3_5_2_1 (capEnd (by decide)))

private lemma row_2_3_5 : certified 277804961049 251778971808 [19, 23, 47] := branch (takeCase row_2_3_5_1 (takeCase row_2_3_5_2 (capEnd (by decide))))

private lemma row_2_3_6_1_1 : certified 2063813055633021 2054516490063360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_6_1 : certified 89731002418827 85604853752640 [23, 47] := branch (takeCase row_2_3_6_1_1 (capEnd (by decide)))

private lemma row_2_3_6 : certified 4722684337833 4280242687632 [19, 23, 47] := branch (takeCase row_2_3_6_1 (capEnd (by decide)))

private lemma row_2_3 : certified 195657 166896 [17, 19, 23, 47] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (capEnd (by decide))))))))

private lemma row_2_4_1_1_1 : certified 15988894383 15862780800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_4_1_1_2 : certified 367744570809 365504907600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_1_3 : certified 8458125128607 8407273824000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_1_4 : certified 194536877957961 193367958901200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_1_5 : certified 4474348193033103 4447463715676800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_1 : certified 695169321 660949200 [23, 47] := branch (takeCase row_2_4_1_1_1 (takeCase row_2_4_1_1_2 (takeCase row_2_4_1_1_3 (takeCase row_2_4_1_1_4 (takeCase row_2_4_1_1_5 (capEnd (by decide)))))))

private lemma row_2_4_1_2_1 : certified 303788993277 302185974240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2_2 : certified 6987146845371 6962868489780 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2_3 : certified 160704377443533 160158566347200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2_4 : certified 3696200681201259 3683659617067860 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_2 : certified 13208217099 12591082260 [23, 47] := branch (takeCase row_2_4_1_2_1 (takeCase row_2_4_1_2_2 (takeCase row_2_4_1_2_3 (takeCase row_2_4_1_2_4 (capEnd (by decide))))))

private lemma row_2_4_1_3_1 : certified 5771990872263 5742326649600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3_2 : certified 132755790062049 132312776551200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3_3 : certified 3053383171427127 3043433124288000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_3 : certified 250956124881 239263610400 [23, 47] := branch (takeCase row_2_4_1_3_1 (takeCase row_2_4_1_3_2 (takeCase row_2_4_1_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_4_1 : certified 109667826572997 109104999481440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_4_2 : certified 2522360011178931 2513961029718180 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_4 : certified 4768166372739 4546041645060 [23, 47] := branch (takeCase row_2_4_1_4_1 (takeCase row_2_4_1_4_2 (capEnd (by decide))))

private lemma row_2_4_1_5_1 : certified 2083688704886943 2072995783286400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_5 : certified 90595161082041 86374824303600 [23, 47] := branch (takeCase row_2_4_1_5_1 (capEnd (by decide)))

private lemma row_2_4_1 : certified 36587859 33047460 [19, 23, 47] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase row_2_4_1_4 (takeCase row_2_4_1_5 (capEnd (by decide)))))))

private lemma row_2_4_2_1_1 : certified 271811204511 270548539200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_2_1_2 : certified 6251657703753 6233889257400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_1_3 : certified 143788127186319 143390725776000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_1_4 : certified 3307126925285337 3297997965703800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_1 : certified 11817878457 11272855800 [23, 47] := branch (takeCase row_2_4_2_1_1 (takeCase row_2_4_2_1_2 (takeCase row_2_4_2_1_3 (takeCase row_2_4_2_1_4 (capEnd (by decide))))))

private lemma row_2_4_2_2_1 : certified 5164412885709 5153949671760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2_2 : certified 118781496371307 118755590353470 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2_3 : certified 2731974416540061 2731593326032800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_2 : certified 224539690683 214747902990 [23, 47] := branch (takeCase row_2_4_2_2_1 (takeCase row_2_4_2_2_2 (takeCase row_2_4_2_2_3 (capEnd (by decide)))))

private lemma row_2_4_2_3_1 : certified 98123844828471 97938571190400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_3_2 : certified 2256848431054833 2256667911178800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_3 : certified 4266254122977 4080773799600 [23, 47] := branch (takeCase row_2_4_2_3_1 (takeCase row_2_4_2_3_2 (capEnd (by decide))))

private lemma row_2_4_2_4_1 : certified 1864353051740949 1860846380044560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_4 : certified 81058828336563 77535265835190 [23, 47] := branch (takeCase row_2_4_2_4_1 (capEnd (by decide)))

private lemma row_2_4_2 : certified 621993603 563642790 [19, 23, 47] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase row_2_4_2_3 (takeCase row_2_4_2_4 (capEnd (by decide))))))

private lemma row_2_4_3_1_1 : certified 4620790476687 4600206432000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_1_2 : certified 106278180963801 105996423204000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_1_3 : certified 2444398162167423 2438109408960000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_1 : certified 200903933769 191675268000 [23, 47] := branch (takeCase row_2_4_3_1_1 (takeCase row_2_4_3_1_2 (takeCase row_2_4_3_1_3 (capEnd (by decide)))))

private lemma row_2_4_3_2_1 : certified 87795019057053 87633932529600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_2_2 : certified 2019285438312219 2019231862036200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_2 : certified 3817174741611 3651413855400 [23, 47] := branch (takeCase row_2_4_3_2_1 (takeCase row_2_4_3_2_2 (capEnd (by decide))))

private lemma row_2_4_3_3_1 : certified 1668105362084007 1665274728384000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_3 : certified 72526320090609 69386447016000 [23, 47] := branch (takeCase row_2_4_3_3_1 (capEnd (by decide)))

private lemma row_2_4_3 : certified 10573891251 9583763400 [19, 23, 47] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (takeCase row_2_4_3_3 (capEnd (by decide)))))

private lemma row_2_4_4_1_1 : certified 78553438103679 78204390609600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_4_1_2 : certified 1806729076384617 1801959500296200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4_1 : certified 3415366874073 3258516275400 [23, 47] := branch (takeCase row_2_4_4_1_1 (takeCase row_2_4_4_1_2 (capEnd (by decide))))

private lemma row_2_4_4_2_1 : certified 1492515323969901 1489793641112880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4_2 : certified 64891970607387 62074735046370 [23, 47] := branch (takeCase row_2_4_4_2_1 (capEnd (by decide)))

private lemma row_2_4_4 : certified 179756151267 162925813770 [19, 23, 47] := branch (takeCase row_2_4_4_1 (takeCase row_2_4_4_2 (capEnd (by decide))))

private lemma row_2_4_5_1_1 : certified 1335408447762543 1329475521628800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_5_1 : certified 58061236859241 55394813401200 [23, 47] := branch (takeCase row_2_4_5_1_1 (capEnd (by decide)))

private lemma row_2_4_5 : certified 3055854571539 2769740670060 [19, 23, 47] := branch (takeCase row_2_4_5_1 (capEnd (by decide)))

private lemma row_2_4 : certified 2152227 1835970 [17, 19, 23, 47] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (capEnd (by decide)))))))

private lemma row_2_5_1_1_1 : certified 175877838213 174491573760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_1_1_2 : certified 4045190278899 4020576678720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_1_3 : certified 93039376414677 92480534092800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_1_4 : certified 2139905657537571 2127059554616640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_1 : certified 7646862531 7270482240 [23, 47] := branch (takeCase row_2_5_1_1_1 (takeCase row_2_5_1_1_2 (takeCase row_2_5_1_1_3 (takeCase row_2_5_1_1_4 (capEnd (by decide))))))

private lemma row_2_5_1_2_1 : certified 3341678926047 3324064480128 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_1_2_2 : certified 76858615299081 76591985729616 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2_3 : certified 1767748151878863 1761754174467840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_2 : certified 145290388089 138502686672 [23, 47] := branch (takeCase row_2_5_1_2_1 (takeCase row_2_5_1_2_2 (takeCase row_2_5_1_2_3 (capEnd (by decide)))))

private lemma row_2_5_1_3_1 : certified 63491899594893 63165949701120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_3_2 : certified 1460313690682539 1455448757696640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_3 : certified 2760517373691 2631914570880 [23, 47] := branch (takeCase row_2_5_1_3_1 (takeCase row_2_5_1_3_2 (capEnd (by decide))))

private lemma row_2_5_1_4_1 : certified 1206346092302967 1200161768899968 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_4 : certified 52449830100129 50006740370832 [23, 47] := branch (takeCase row_2_5_1_4_1 (capEnd (by decide)))

private lemma row_2_5_1 : certified 402466449 363524112 [19, 23, 47] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase row_2_5_1_3 (takeCase row_2_5_1_4 (capEnd (by decide))))))

private lemma row_2_5_2_1_1 : certified 2989923249621 2976050730240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_2_1_2 : certified 68768234741283 68573168909280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_1_3 : certified 1581669399049509 1577306887027200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_1 : certified 129996663027 124002113760 [23, 47] := branch (takeCase row_2_5_2_1_1 (takeCase row_2_5_2_1_2 (takeCase row_2_5_2_1_3 (capEnd (by decide)))))

private lemma row_2_5_2_2_1 : certified 56808541742799 56693766411072 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_2_2 : certified 1306596460084377 1306318867721784 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_2 : certified 2469936597513 2362240267128 [23, 47] := branch (takeCase row_2_5_2_2_1 (takeCase row_2_5_2_2_2 (capEnd (by decide))))

private lemma row_2_5_2_3_1 : certified 1079362293113181 1077330364346880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_3 : certified 46928795352747 44888765181120 [23, 47] := branch (takeCase row_2_5_2_3_1 (capEnd (by decide)))

private lemma row_2_5_2 : certified 6841929633 6200105688 [19, 23, 47] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase row_2_5_2_3 (capEnd (by decide)))))

private lemma row_2_5_3_1_1 : certified 50828695243557 50602556390400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_3_1_2 : certified 1169059990601811 1165967236828800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3_1 : certified 2209943271459 2108439849600 [23, 47] := branch (takeCase row_2_5_3_1_1 (takeCase row_2_5_3_1_2 (capEnd (by decide))))

private lemma row_2_5_3_2_1 : certified 965745209627583 963978699237120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3_2 : certified 41988922157721 40165779134880 [23, 47] := branch (takeCase row_2_5_3_2_1 (capEnd (by decide)))

private lemma row_2_5_3 : certified 116312803761 105421992480 [19, 23, 47] := branch (takeCase row_2_5_3_1 (takeCase row_2_5_3_2 (capEnd (by decide))))

private lemma row_2_5_4_1_1 : certified 864087819140469 860253152613120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_4_1 : certified 37569035614803 35843881358880 [23, 47] := branch (takeCase row_2_5_4_1_1 (capEnd (by decide)))

private lemma row_2_5_4 : certified 1977317663937 1792194067944 [19, 23, 47] := branch (takeCase row_2_5_4_1 (capEnd (by decide)))

private lemma row_2_5 : certified 23674497 20195784 [17, 19, 23, 47] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (capEnd (by decide))))))

private lemma row_2_6_1_1_1 : certified 1934656220343 1919408296320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_6_1_1_2 : certified 44497093067889 44226366161040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_1_3 : certified 1023433140561447 1017286397049600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_1 : certified 84115487841 79975345680 [23, 47] := branch (takeCase row_2_6_1_1_1 (takeCase row_2_6_1_1_2 (takeCase row_2_6_1_1_3 (capEnd (by decide)))))

private lemma row_2_6_1_2_1 : certified 36758468186517 36564728044896 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2_2 : certified 845444768289891 842512275367812 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_2 : certified 1598194268979 1523530335204 [23, 47] := branch (takeCase row_2_6_1_2_1 (takeCase row_2_6_1_2_2 (capEnd (by decide))))

private lemma row_2_6_1_3_1 : certified 698410895543823 694825803267840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_3 : certified 30365691110601 28951075136160 [23, 47] := branch (takeCase row_2_6_1_3_1 (capEnd (by decide)))

private lemma row_2_6_1 : certified 4427130939 3998767284 [19, 23, 47] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase row_2_6_1_3 (capEnd (by decide)))))

private lemma row_2_6_2_1_1 : certified 32889155745831 32736574831680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_6_2_1_2 : certified 756450582154113 754305245079960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2_1 : certified 1429963293297 1364023951320 [23, 47] := branch (takeCase row_2_6_2_1_1 (takeCase row_2_6_2_1_2 (capEnd (by decide))))

private lemma row_2_6_2_2_1 : certified 624893959170789 623631750543504 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2_2 : certified 27169302572643 25984656272646 [23, 47] := branch (takeCase row_2_6_2_2_1 (capEnd (by decide)))

private lemma row_2_6_2 : certified 75261225963 68201197566 [19, 23, 47] := branch (takeCase row_2_6_2_1 (takeCase row_2_6_2_2 (capEnd (by decide))))

private lemma row_2_6_3_1_1 : certified 559115647679127 556628405932800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_3_1 : certified 24309375986049 23192850247200 [23, 47] := branch (takeCase row_2_6_3_1_1 (capEnd (by decide)))

private lemma row_2_6_3 : certified 1279440841371 1159642512360 [19, 23, 47] := branch (takeCase row_2_6_3_1 (capEnd (by decide)))

private lemma row_2_6 : certified 260419467 222153738 [17, 19, 23, 47] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (capEnd (by decide)))))

private lemma row_2_7_1_1_1 : certified 21281218423773 21113492244480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_7_1_1_2 : certified 489468023746779 486490050466560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1_1 : certified 925270366251 879728843520 [23, 47] := branch (takeCase row_2_7_1_1_1 (takeCase row_2_7_1_1_2 (capEnd (by decide))))

private lemma row_2_7_1_2_1 : certified 404343150051687 402212027257344 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1_2 : certified 17580136958769 16758834469056 [23, 47] := branch (takeCase row_2_7_1_2_1 (capEnd (by decide)))

private lemma row_2_7_1_3_1 : certified 7682519850982053 7643084192501760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1_3 : certified 334022602216611 318461841354240 [23, 47] := branch (takeCase row_2_7_1_3_1 (capEnd (by decide)))

private lemma row_2_7_1 : certified 48698440329 43986442176 [19, 23, 47] := branch (takeCase row_2_7_1_1 (takeCase row_2_7_1_2 (takeCase row_2_7_1_3 (capEnd (by decide)))))

private lemma row_2_7_2_1_1 : certified 361780713204141 360102339947520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_2_1_2 : certified 8320956403695243 8297358082957440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_2_1 : certified 15729596226267 15004264164480 [23, 47] := branch (takeCase row_2_7_2_1_1 (takeCase row_2_7_2_1_2 (capEnd (by decide))))

private lemma row_2_7_2_2_1 : certified 6873833550878679 6859949576000256 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_2_2 : certified 298862328299073 285831232333344 [23, 47] := branch (takeCase row_2_7_2_2_1 (capEnd (by decide)))

private lemma row_2_7_2 : certified 827873485593 750213208224 [19, 23, 47] := branch (takeCase row_2_7_2_1 (takeCase row_2_7_2_2 (capEnd (by decide))))

private lemma row_2_7_3_1_1 : certified 6150272124470397 6122912750899200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_3_1 : certified 267403135846539 255121364620800 [23, 47] := branch (takeCase row_2_7_3_1_1 (capEnd (by decide)))

private lemma row_2_7_3 : certified 14073849255081 12756068231040 [19, 23, 47] := branch (takeCase row_2_7_3_1 (capEnd (by decide)))

private lemma row_2_7 : certified 2864614137 2443691232 [17, 19, 23, 47] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1_1_1 : certified 234093402661503 232248415674240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_8_1_1_2 : certified 5384148261214569 5351390577827280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_8_1_1 : certified 10177974028761 9677017319760 [23, 47] := branch (takeCase row_2_8_1_1_1 (takeCase row_2_8_1_1_2 (capEnd (by decide))))

private lemma row_2_8_1_2_1 : certified 4447774650568557 4424332318594272 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_8_1_2 : certified 193381506546459 184347179941428 [23, 47] := branch (takeCase row_2_8_1_2_1 (capEnd (by decide)))

private lemma row_2_8_1 : certified 535682843619 483850865988 [19, 23, 47] := branch (takeCase row_2_8_1_1 (takeCase row_2_8_1_2 (capEnd (by decide))))

private lemma row_2_8_2_1_1 : certified 3979587845245551 3961125756221760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_8_2_1 : certified 173025558488937 165046906509240 [23, 47] := branch (takeCase row_2_8_2_1_1 (capEnd (by decide)))

private lemma row_2_8_2 : certified 9106608341523 8252345325462 [19, 23, 47] := branch (takeCase row_2_8_2_1 (capEnd (by decide)))

private lemma row_2_8 : certified 31510755507 26880603666 [17, 19, 23, 47] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1_1_1 : certified 2575027429276533 2554732573401600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_9_1_1 : certified 111957714316371 106447190558400 [23, 47] := branch (takeCase row_2_9_1_1_1 (capEnd (by decide)))

private lemma row_2_9_1 : certified 5892511279809 5322359527920 [19, 23, 47] := branch (takeCase row_2_9_1_1 (capEnd (by decide)))

private lemma row_2_9 : certified 346618310577 295686640440 [17, 19, 23, 47] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2 : certified 147 114 [11, 17, 19, 23, 47] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (capEnd (by decide)))))))))))

private lemma row_3_1_1_1_1 : certified 84088851 82944000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_1_2 : certified 1934043573 1911168000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_1_3 : certified 44483002179 43960320000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_1_4 : certified 1023109050117 1011090816000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_1_5 : certified 23531508152691 23255092224000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_1_6 : certified 541224687511893 534867124608000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_1 : certified 3656037 3456000 [23, 47] := branch (takeCase row_3_1_1_1_1 (takeCase row_3_1_1_1_2 (takeCase row_3_1_1_1_3 (takeCase row_3_1_1_1_4 (takeCase row_3_1_1_1_5 (takeCase row_3_1_1_1_6 (capEnd (by decide))))))))

private lemma row_3_1_1_2_1 : certified 1597688169 1580083200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2_2 : certified 36746827887 36407750400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2_3 : certified 845177041401 837444096000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2_4 : certified 19439071952223 19261280044800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_2_5 : certified 447098654901129 443009506867200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_2 : certified 69464703 65836800 [23, 47] := branch (takeCase row_3_1_1_2_1 (takeCase row_3_1_1_2_2 (takeCase row_3_1_1_2_3 (takeCase row_3_1_1_2_4 (takeCase row_3_1_1_2_5 (capEnd (by decide)))))))

private lemma row_3_1_1_3_1 : certified 30356075211 30025728000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3_2 : certified 698189729853 691842816000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3_3 : certified 16058363786619 15913635840000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3_4 : certified 369342367092237 366014875392000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_3_5 : certified 8494874443121451 8418343385088000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_3 : certified 1319829357 1251072000 [23, 47] := branch (takeCase row_3_1_1_3_1 (takeCase row_3_1_1_3_2 (takeCase row_3_1_1_3_3 (takeCase row_3_1_1_3_4 (takeCase row_3_1_1_3_5 (capEnd (by decide)))))))

private lemma row_3_1_1_4_1 : certified 576765429009 570492979200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4_2 : certified 13265604867207 13145109062400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4_3 : certified 305108911945761 302361278976000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_4_4 : certified 7017504974752503 6954333186988800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_4 : certified 25076757783 23770540800 [23, 47] := branch (takeCase row_3_1_1_4_1 (takeCase row_3_1_1_4_2 (takeCase row_3_1_1_4_3 (takeCase row_3_1_1_4_4 (capEnd (by decide))))))

private lemma row_3_1_1_5_1 : certified 10958543151171 10839370752000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5_2 : certified 252046492476933 249757167744000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5_3 : certified 5797069326969459 5744866498560000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 476458397877 451640448000 [23, 47] := branch (takeCase row_3_1_1_5_1 (takeCase row_3_1_1_5_2 (takeCase row_3_1_1_5_3 (capEnd (by decide)))))

private lemma row_3_1_1_6_1 : certified 208212319872249 205948048435200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_6_2 : certified 4788883357061727 4745386282694400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_6 : certified 9052709559663 8581168684800 [23, 47] := branch (takeCase row_3_1_1_6_1 (takeCase row_3_1_1_6_2 (capEnd (by decide))))

private lemma row_3_1_1_7_1 : certified 3956034077572731 3913012924416000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_7 : certified 172001481633597 163042205184000 [23, 47] := branch (takeCase row_3_1_1_7_1 (capEnd (by decide)))

private lemma row_3_1_1 : certified 192423 172800 [19, 23, 47] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase row_3_1_1_6 (takeCase row_3_1_1_7 (capEnd (by decide)))))))))

private lemma row_3_1_2_1_1 : certified 1429510467 1414656000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_2_1_2 : certified 32878740741 32596032000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_1_3 : certified 756211037043 749767680000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_1_4 : certified 17392853851989 17244715584000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_1_5 : certified 400035638595747 396628517376000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_1 : certified 62152629 58944000 [23, 47] := branch (takeCase row_3_1_2_1_1 (takeCase row_3_1_2_1_2 (takeCase row_3_1_2_1_3 (takeCase row_3_1_2_1_4 (takeCase row_3_1_2_1_5 (capEnd (by decide)))))))

private lemma row_3_1_2_2_1 : certified 27160698873 26949196800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2_2 : certified 624696074079 620954409600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2_3 : certified 14368009703817 14283074304000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2_4 : certified 330464223187791 328511831875200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_2_5 : certified 7600677133319193 7555773256012800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_2 : certified 1180899951 1122883200 [23, 47] := branch (takeCase row_3_1_2_2_1 (takeCase row_3_1_2_2_2 (takeCase row_3_1_2_2_3 (takeCase row_3_1_2_2_4 (takeCase row_3_1_2_2_5 (capEnd (by decide)))))))

private lemma row_3_1_2_3_1 : certified 516053278587 512105472000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3_2 : certified 11869225407501 11799763584000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3_3 : certified 272992184372523 271415900160000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_3_4 : certified 6278820240568029 6242587041408000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 22437099069 21337728000 [23, 47] := branch (takeCase row_3_1_2_3_1 (takeCase row_3_1_2_3_2 (takeCase row_3_1_2_3_3 (takeCase row_3_1_2_3_4 (capEnd (by decide))))))

private lemma row_3_1_2_4_1 : certified 9805012293153 9730074700800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4_2 : certified 225515282742519 224197137897600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_4_3 : certified 5186851503077937 5156939591424000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_4 : certified 426304882311 405419779200 [23, 47] := branch (takeCase row_3_1_2_4_1 (takeCase row_3_1_2_4_2 (takeCase row_3_1_2_4_3 (capEnd (by decide)))))

private lemma row_3_1_2_5_1 : certified 186295233569907 184871490048000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_5_2 : certified 4284790372107861 4259747249856000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_5 : certified 8099792763909 7702978752000 [23, 47] := branch (takeCase row_3_1_2_5_1 (takeCase row_3_1_2_5_2 (capEnd (by decide))))

private lemma row_3_1_2_6_1 : certified 3539609437828233 3512558381644800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_6 : certified 153896062514271 146356599235200 [23, 47] := branch (takeCase row_3_1_2_6_1 (capEnd (by decide)))

private lemma row_3_1_2 : certified 3271191 2947200 [19, 23, 47] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase row_3_1_2_5 (takeCase row_3_1_2_6 (capEnd (by decide))))))))

private lemma row_3_1_3_1_1 : certified 24301677939 24053760000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_3_1_2 : certified 558938592597 554238720000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_1_3 : certified 12855587629731 12748492800000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_1_4 : certified 295678515483813 293216336640000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_1_5 : certified 6800605856127699 6743976744960000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_1 : certified 1056594693 1002240000 [23, 47] := branch (takeCase row_3_1_3_1_1 (takeCase row_3_1_3_1_2 (takeCase row_3_1_3_1_3 (takeCase row_3_1_3_1_4 (takeCase row_3_1_3_1_5 (capEnd (by decide)))))))

private lemma row_3_1_3_2_1 : certified 461731880841 458224128000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2_2 : certified 10619833259343 10558247616000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2_3 : certified 244256164964889 242858787840000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_2_4 : certified 5617891794192447 5585771212992000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_2 : certified 20075299167 19092672000 [23, 47] := branch (takeCase row_3_1_3_2_1 (takeCase row_3_1_3_2_2 (takeCase row_3_1_3_2_3 (takeCase row_3_1_3_2_4 (capEnd (by decide))))))

private lemma row_3_1_3_3_1 : certified 8772905735979 8707461120000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3_2 : certified 201776831927517 200634416640000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_3_3 : certified 4640867134332891 4614954393600000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_3 : certified 381430684173 362810880000 [23, 47] := branch (takeCase row_3_1_3_3_1 (takeCase row_3_1_3_3_2 (takeCase row_3_1_3_3_3 (capEnd (by decide)))))

private lemma row_3_1_3_4_1 : certified 166685208983601 165442963968000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_4_2 : certified 3833759806622823 3812081628096000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_4 : certified 7247182999287 6893456832000 [23, 47] := branch (takeCase row_3_1_3_4_1 (takeCase row_3_1_3_4_2 (capEnd (by decide))))

private lemma row_3_1_3_5_1 : certified 3167018970688419 3143417518080000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_5 : certified 137696476986453 130975729920000 [23, 47] := branch (takeCase row_3_1_3_5_1 (capEnd (by decide)))

private lemma row_3_1_3 : certified 55610247 50112000 [19, 23, 47] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase row_3_1_3_4 (takeCase row_3_1_3_5 (capEnd (by decide)))))))

private lemma row_3_1_4_1_1 : certified 413128524963 408918528000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_4_1_2 : certified 9501956074149 9422164416000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_1_3 : certified 218544989705427 216726819840000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_1_4 : certified 5026534763224821 4984733894592000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_1 : certified 17962109781 17038272000 [23, 47] := branch (takeCase row_3_1_4_1_1 (takeCase row_3_1_4_1_2 (takeCase row_3_1_4_1_3 (takeCase row_3_1_4_1_4 (capEnd (by decide))))))

private lemma row_3_1_4_2_1 : certified 7849441974297 7789897958400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2_2 : certified 180537165408831 179492232124800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2_3 : certified 4152354804403113 4128645917952000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_2 : certified 341280085839 324579081600 [23, 47] := branch (takeCase row_3_1_4_2_1 (takeCase row_3_1_4_2_2 (takeCase row_3_1_4_2_3 (capEnd (by decide)))))

private lemma row_3_1_4_3_1 : certified 149139397511643 148028507136000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_3_2 : certified 3430206142767789 3410823518592000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_3 : certified 6484321630941 6167854464000 [23, 47] := branch (takeCase row_3_1_4_3_1 (takeCase row_3_1_4_3_2 (capEnd (by decide))))

private lemma row_3_1_4_4_1 : certified 2833648552721217 2812562081510400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_4 : certified 123202110987879 117190086729600 [23, 47] := branch (takeCase row_3_1_4_4_1 (capEnd (by decide)))

private lemma row_3_1_4 : certified 945374199 851913600 [19, 23, 47] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase row_3_1_4_3 (takeCase row_3_1_4_4 (capEnd (by decide))))))

private lemma row_3_1_5_1_1 : certified 7023184924371 6951619584000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_1_2 : certified 161533253260533 160176901248000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_1_3 : certified 3715264824992259 3684358379520000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_1 : certified 305355866277 289650816000 [23, 47] := branch (takeCase row_3_1_5_1_1 (takeCase row_3_1_5_1_2 (takeCase row_3_1_5_1_3 (capEnd (by decide)))))

private lemma row_3_1_5_2_1 : certified 133440513563049 132428353075200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_2_2 : certified 3069131811950127 3051369968774400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_2 : certified 5801761459263 5517848044800 [23, 47] := branch (takeCase row_3_1_5_2_1 (takeCase row_3_1_5_2_2 (capEnd (by decide))))

private lemma row_3_1_5_3_1 : certified 2535369757697931 2516486289408000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_3 : certified 110233467725997 104853595392000 [23, 47] := branch (takeCase row_3_1_5_3_1 (capEnd (by decide)))

private lemma row_3_1_5 : certified 16071361383 14482540800 [19, 23, 47] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (takeCase row_3_1_5_3 (capEnd (by decide)))))

private lemma row_3_1_6_1_1 : certified 119394143714307 118177537536000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_6_1_2 : certified 2746065305429061 2723007427392000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6_1 : certified 5191049726709 4924064064000 [23, 47] := branch (takeCase row_3_1_6_1_1 (takeCase row_3_1_6_1_2 (capEnd (by decide))))

private lemma row_3_1_6_2_1 : certified 2268488730571833 2251282090060800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6_2 : certified 98629944807471 93803420419200 [23, 47] := branch (takeCase row_3_1_6_2_1 (capEnd (by decide)))

private lemma row_3_1_6 : certified 273213143511 246203203200 [19, 23, 47] := branch (takeCase row_3_1_6_1 (takeCase row_3_1_6_2 (capEnd (by decide))))

private lemma row_3_1_7_1_1 : certified 2029700443143219 2009018142720000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_7_1 : certified 88247845354053 83709089280000 [23, 47] := branch (takeCase row_3_1_7_1_1 (capEnd (by decide)))

private lemma row_3_1_7 : certified 4644623439687 4185454464000 [19, 23, 47] := branch (takeCase row_3_1_7_1 (capEnd (by decide)))

private lemma row_3_1 : certified 11319 9600 [17, 19, 23, 47] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (capEnd (by decide)))))))))

private lemma row_3_2_1_1_1 : certified 924977361 919296000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_3_2_1_1_2 : certified 21274479303 21182112000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_1_3 : certified 489313023969 487226880000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_1_4 : certified 11254199551287 11206256544000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_1_5 : certified 258846589679601 257743938816000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_1_6 : certified 5953471562630823 5928110631072000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_1 : certified 40216407 38304000 [23, 47] := branch (takeCase row_3_2_1_1_1 (takeCase row_3_2_1_1_2 (takeCase row_3_2_1_1_3 (takeCase row_3_2_1_1_4 (takeCase row_3_2_1_1_5 (takeCase row_3_2_1_1_6 (capEnd (by decide))))))))

private lemma row_3_2_1_2_1 : certified 17574569859 17512588800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2_2 : certified 404215106757 403519233600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2_3 : certified 9296947455411 9281672064000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2_4 : certified 213829791474453 213479187163200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_2_5 : certified 4918085203912419 4910022034444800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_2 : certified 764111733 729691200 [23, 47] := branch (takeCase row_3_2_1_2_1 (takeCase row_3_2_1_2_2 (takeCase row_3_2_1_2_3 (takeCase row_3_2_1_2_4 (takeCase row_3_2_1_2_5 (capEnd (by decide)))))))

private lemma row_3_2_1_3_1 : certified 333916827321 332785152000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3_2 : certified 7680087028383 7667924544000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3_3 : certified 176642001652809 176376130560000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3_4 : certified 4062766038014607 4056664868928000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_3 : certified 14518122927 13866048000 [23, 47] := branch (takeCase row_3_2_1_3_1 (takeCase row_3_2_1_3_2 (takeCase row_3_2_1_3_3 (takeCase row_3_2_1_3_4 (capEnd (by decide))))))

private lemma row_3_2_1_4_1 : certified 6344419719099 6322963852800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4_2 : certified 145921653539277 145691625441600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4_3 : certified 3356198031403371 3351170841984000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_4 : certified 275844335613 263456827200 [23, 47] := branch (takeCase row_3_2_1_4_1 (takeCase row_3_2_1_4_2 (takeCase row_3_2_1_4_3 (capEnd (by decide)))))

private lemma row_3_2_1_5_1 : certified 120543974662881 120136359168000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_5_2 : certified 2772511417246263 2768141942496000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_5 : certified 5241042376647 5005681632000 [23, 47] := branch (takeCase row_3_2_1_5_1 (takeCase row_3_2_1_5_2 (capEnd (by decide))))

private lemma row_3_2_1_6_1 : certified 2290335518594739 2282590870156800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_6 : certified 99579805156293 95107952923200 [23, 47] := branch (takeCase row_3_2_1_6_1 (capEnd (by decide)))

private lemma row_3_2_1 : certified 2116653 1915200 [19, 23, 47] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase row_3_2_1_5 (takeCase row_3_2_1_6 (capEnd (by decide))))))))

private lemma row_3_2_2_1_1 : certified 15724615137 15679104000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_2_1_2 : certified 361666148151 361272688000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_1_3 : certified 8318321407473 8309925120000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_1_4 : certified 191321392371879 191128931056000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_1_5 : certified 4400392024553217 4395966067584000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_1 : certified 683678919 653296000 [23, 47] := branch (takeCase row_3_2_2_1_1 (takeCase row_3_2_2_1_2 (takeCase row_3_2_2_1_3 (takeCase row_3_2_2_1_4 (takeCase row_3_2_2_1_5 (capEnd (by decide)))))))

private lemma row_3_2_2_2_1 : certified 298767687603 298686931200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2_2 : certified 6871656814869 6882244706400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2_3 : certified 158048106741987 158304073536000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2_4 : certified 3635106455065701 3641006136616800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_2 : certified 12989899461 12445288800 [23, 47] := branch (takeCase row_3_2_2_2_1 (takeCase row_3_2_2_2_2 (takeCase row_3_2_2_2_3 (takeCase row_3_2_2_2_4 (capEnd (by decide))))))

private lemma row_3_2_2_3_1 : certified 5676586064457 5675835648000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3_2 : certified 130561479482511 130780713056000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3_3 : certified 3002914028097753 3008192893440000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_3 : certified 246808089759 236493152000 [23, 47] := branch (takeCase row_3_2_2_3_1 (takeCase row_3_2_2_3_2 (takeCase row_3_2_2_3_3 (capEnd (by decide)))))

private lemma row_3_2_2_4_1 : certified 107855135224683 107841661267200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_4_2 : certified 2480668110167709 2484851611698400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_4 : certified 4689353705421 4493402552800 [23, 47] := branch (takeCase row_3_2_2_4_1 (takeCase row_3_2_2_4_2 (capEnd (by decide))))

private lemma row_3_2_2_5_1 : certified 2049247569268977 2048992348032000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_5 : certified 89097720402999 85374681168000 [23, 47] := branch (takeCase row_3_2_2_5_1 (capEnd (by decide)))

private lemma row_3_2_2 : certified 35983101 32664800 [19, 23, 47] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase row_3_2_2_4 (takeCase row_3_2_2_5 (capEnd (by decide)))))))

private lemma row_3_2_3_1_1 : certified 267318457329 266595840000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_3_1_2 : certified 6148324518567 6142812480000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_1_3 : certified 141411463927041 141295795200000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_1_4 : certified 3252463670321943 3249814397760000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_1 : certified 11622541623 11108160000 [23, 47] := branch (takeCase row_3_2_3_1_1 (takeCase row_3_2_3_1_2 (takeCase row_3_2_3_1_3 (takeCase row_3_2_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_3_2_1 : certified 5079050689251 5078650752000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2_2 : certified 116818165852773 117020577744000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2_3 : certified 2686817814613779 2691684898560000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_2 : certified 220828290837 211610448000 [23, 47] := branch (takeCase row_3_2_3_2_1 (takeCase row_3_2_3_2_2 (takeCase row_3_2_3_2_3 (capEnd (by decide)))))

private lemma row_3_2_3_3_1 : certified 96501963095769 96507694080000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_3_2 : certified 2219545151202687 2223698117760000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_3 : certified 4195737525903 4021153920000 [23, 47] := branch (takeCase row_3_2_3_3_1 (takeCase row_3_2_3_3_2 (capEnd (by decide))))

private lemma row_3_2_3_4_1 : certified 1833537298819611 1833659517312000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_4 : certified 79719012992157 76402479888000 [23, 47] := branch (takeCase row_3_2_3_4_1 (capEnd (by decide)))

private lemma row_3_2_3 : certified 611712717 555408000 [19, 23, 47] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase row_3_2_3_3 (takeCase row_3_2_3_4 (capEnd (by decide))))))

private lemma row_3_2_4_1_1 : certified 4544413774593 4532180352000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_1_2 : certified 104521516815639 104428988944000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_1_3 : certified 2403994886759697 2402055586560000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_1 : certified 197583207591 188840848000 [23, 47] := branch (takeCase row_3_2_4_1_1 (takeCase row_3_2_4_1_2 (takeCase row_3_2_4_1_3 (capEnd (by decide)))))

private lemma row_3_2_4_2_1 : certified 86343861717267 86338035705600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_2_2 : certified 1985908819497141 1989372239383200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_2 : certified 3754080944229 3597418154400 [23, 47] := branch (takeCase row_3_2_4_2_1 (takeCase row_3_2_4_2_2 (capEnd (by decide))))

private lemma row_3_2_4_3_1 : certified 1640533372628073 1640649287424000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_3 : certified 71327537940351 68360386976000 [23, 47] := branch (takeCase row_3_2_4_3_1 (capEnd (by decide)))

private lemma row_3_2_4 : certified 10399116189 9442042400 [19, 23, 47] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase row_3_2_4_3 (capEnd (by decide)))))

private lemma row_3_2_5_1_1 : certified 77255034168081 77047117056000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_5_1_2 : certified 1776865785865863 1775293988832000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5_1 : certified 3358914529047 3210296544000 [23, 47] := branch (takeCase row_3_2_5_1_1 (takeCase row_3_2_5_1_2 (capEnd (by decide))))

private lemma row_3_2_5_2_1 : certified 1467845649193539 1467747579916800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5_2 : certified 63819376051893 61156149163200 [23, 47] := branch (takeCase row_3_2_5_2_1 (capEnd (by decide)))

private lemma row_3_2_5 : certified 176784975213 160514827200 [19, 23, 47] := branch (takeCase row_3_2_5_1 (takeCase row_3_2_5_2 (capEnd (by decide))))

private lemma row_3_2_6_1_1 : certified 1313335580857377 1309801041024000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_6_1 : certified 57101546993799 54575043376000 [23, 47] := branch (takeCase row_3_2_6_1_1 (capEnd (by decide)))

private lemma row_3_2_6 : certified 3005344578621 2728752168800 [19, 23, 47] := branch (takeCase row_3_2_6_1 (capEnd (by decide)))

private lemma row_3_2 : certified 124509 106400 [17, 19, 23, 47] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (capEnd (by decide))))))))

private lemma row_3_3_1_1_1 : certified 10174750971 10119168000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_3_1_1_2 : certified 234019272333 233162496000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_1_3 : certified 5382443263659 5363159040000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_1_4 : certified 123796195064157 123353079552000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_1_5 : certified 2847312486475611 2837121251328000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_1 : certified 442380477 421632000 [23, 47] := branch (takeCase row_3_3_1_1_1 (takeCase row_3_3_1_1_2 (takeCase row_3_3_1_1_3 (takeCase row_3_3_1_1_4 (takeCase row_3_3_1_1_5 (capEnd (by decide)))))))

private lemma row_3_3_1_2_1 : certified 193320268449 192770150400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2_2 : certified 4446366174327 4441745548800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2_3 : certified 102266422009521 102168179712000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2_4 : certified 2352127706218983 2349876165465600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_2 : certified 8405229063 8032089600 [23, 47] := branch (takeCase row_3_3_1_2_1 (takeCase row_3_3_1_2_2 (takeCase row_3_3_1_2_3 (takeCase row_3_3_1_2_4 (capEnd (by decide))))))

private lemma row_3_3_1_3_1 : certified 3673085100531 3663138816000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_3_2 : certified 84480957312213 84404823552000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3_3 : certified 1943062018180899 1941463572480000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_3 : certified 159699352197 152630784000 [23, 47] := branch (takeCase row_3_3_1_3_1 (takeCase row_3_3_1_3_2 (takeCase row_3_3_1_3_3 (capEnd (by decide)))))

private lemma row_3_3_1_4_1 : certified 69788616910089 69600143462400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_4_2 : certified 1605138188932047 1603703305612800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_4 : certified 3034287691743 2900005977600 [23, 47] := branch (takeCase row_3_3_1_4_1 (takeCase row_3_3_1_4_2 (capEnd (by decide))))

private lemma row_3_3_1_5_1 : certified 1325983721291691 1322403231744000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_5 : certified 57651466143117 55100134656000 [23, 47] := branch (takeCase row_3_3_1_5_1 (capEnd (by decide)))

private lemma row_3_3_1 : certified 23283183 21081600 [19, 23, 47] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase row_3_3_1_4 (takeCase row_3_3_1_5 (capEnd (by decide)))))))

private lemma row_3_3_2_1_1 : certified 172970766507 172588032000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_2_1_2 : certified 3978327629661 3976715904000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_2_1_3 : certified 91501535482203 91471656960000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_1_4 : certified 2104535316090669 2103855301248000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_1 : certified 7520468109 7191168000 [23, 47] := branch (takeCase row_3_3_2_1_1 (takeCase row_3_3_2_1_2 (takeCase row_3_3_2_1_3 (takeCase row_3_3_2_1_4 (capEnd (by decide))))))

private lemma row_3_3_2_2_1 : certified 3286444563633 3287802009600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_2_2_2 : certified 75588224963559 75756437971200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2_3 : certified 1738529174161857 1742535065088000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_2 : certified 142888894071 136991750400 [23, 47] := branch (takeCase row_3_3_2_2_1 (takeCase row_3_3_2_2_2 (takeCase row_3_3_2_2_3 (capEnd (by decide)))))

private lemma row_3_3_2_3_1 : certified 62442446709027 62476867584000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_3_2 : certified 1436176274307621 1439571157248000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_3 : certified 2714888987349 2603202816000 [23, 47] := branch (takeCase row_3_3_2_3_1 (takeCase row_3_3_2_3_2 (capEnd (by decide))))

private lemma row_3_3_2_4_1 : certified 1186406487471513 1187069113497600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_4 : certified 51582890759631 49461213062400 [23, 47] := branch (takeCase row_3_3_2_4_1 (capEnd (by decide)))

private lemma row_3_3_2 : certified 395814111 359558400 [19, 23, 47] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase row_3_3_2_3 (takeCase row_3_3_2_4 (capEnd (by decide))))))

private lemma row_3_3_3_1_1 : certified 2940503030619 2934558720000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_3_1_2 : certified 67631569704237 67617123840000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_1_3 : certified 1555526103197451 1555316121600000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_1 : certified 127847957853 122273280000 [23, 47] := branch (takeCase row_3_3_3_1_1 (takeCase row_3_3_3_1_2 (takeCase row_3_3_3_1_3 (capEnd (by decide)))))

private lemma row_3_3_3_2_1 : certified 55869557581761 55903343616000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_2_2 : certified 1284999824380503 1288106209152000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_2 : certified 2429111199207 2329305984000 [23, 47] := branch (takeCase row_3_3_3_2_1 (takeCase row_3_3_3_2_2 (capEnd (by decide))))

private lemma row_3_3_3_3_1 : certified 1061521594053459 1062310256640000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_3 : certified 46153112784933 44262927360000 [23, 47] := branch (takeCase row_3_3_3_3_1 (capEnd (by decide)))

private lemma row_3_3_3 : certified 6728839887 6113664000 [19, 23, 47] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase row_3_3_3_3 (capEnd (by decide)))))

private lemma row_3_3_4_1_1 : certified 49988551520523 49888060416000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_4_1_2 : certified 1149736684972029 1149504058752000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4_1 : certified 2173415283501 2078669184000 [23, 47] := branch (takeCase row_3_3_4_1_1 (takeCase row_3_3_4_1_2 (capEnd (by decide))))

private lemma row_3_3_4_2_1 : certified 949782478889937 950367550924800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4_2 : certified 41294890386519 39598647955200 [23, 47] := branch (takeCase row_3_3_4_2_1 (capEnd (by decide)))

private lemma row_3_3_4 : certified 114390278079 103933459200 [19, 23, 47] := branch (takeCase row_3_3_4_1 (takeCase row_3_3_4_2 (capEnd (by decide))))

private lemma row_3_3_5_1_1 : certified 849805375848891 848097589248000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_5_1 : certified 36948059819517 35337399552000 [23, 47] := branch (takeCase row_3_3_5_1_1 (capEnd (by decide)))

private lemma row_3_3_5 : certified 1944634727343 1766869977600 [19, 23, 47] := branch (takeCase row_3_3_5_1 (capEnd (by decide)))

private lemma row_3_3 : certified 1369599 1171200 [17, 19, 23, 47] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (capEnd (by decide)))))))

private lemma row_3_4_1_1_1 : certified 111922260681 111317760000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_1_2 : certified 2574211995663 2564946720000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_1_3 : certified 59206875900249 58998412800000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_1_4 : certified 1361758145705727 1356968132640000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_1 : certified 4866185247 4638240000 [23, 47] := branch (takeCase row_3_4_1_1_1 (takeCase row_3_4_1_1_2 (takeCase row_3_4_1_1_3 (takeCase row_3_4_1_1_4 (capEnd (by decide))))))

private lemma row_3_4_1_2_1 : certified 2126522952939 2120603328000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_2_2 : certified 48910027917597 48862235016000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2_3 : certified 1124930642104731 1123919763840000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_2 : certified 92457519693 88358472000 [23, 47] := branch (takeCase row_3_4_1_2_1 (takeCase row_3_4_1_2_2 (takeCase row_3_4_1_2_3 (capEnd (by decide)))))

private lemma row_3_4_1_3_1 : certified 40403936105841 40297029120000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_3_2 : certified 929290530434343 928510712640000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_3 : certified 1756692874167 1679042880000 [23, 47] := branch (takeCase row_3_4_1_3_1 (takeCase row_3_4_1_3_2 (capEnd (by decide))))

private lemma row_3_4_1_4_1 : certified 767674786010979 765649119168000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_4 : certified 33377164609173 31902046632000 [23, 47] := branch (takeCase row_3_4_1_4_1 (capEnd (by decide)))

private lemma row_3_4_1 : certified 256115013 231912000 [19, 23, 47] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase row_3_4_1_4 (capEnd (by decide))))))

private lemma row_3_4_2_1_1 : certified 1902678431577 1898586240000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_2_1_2 : certified 43761603926271 43746591280000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_1_3 : certified 1006516890304233 1006250707200000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_1 : certified 82725149199 79107760000 [23, 47] := branch (takeCase row_3_4_2_1_1 (takeCase row_3_4_2_1_2 (takeCase row_3_4_2_1_3 (capEnd (by decide)))))

private lemma row_3_4_2_2_1 : certified 36150890199963 36168067872000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2_2 : certified 831470474599149 833372563884000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 1571777834781 1507002828000 [23, 47] := branch (takeCase row_3_4_2_2_1 (takeCase row_3_4_2_2_2 (capEnd (by decide))))

private lemma row_3_4_2_3_1 : certified 686866913799297 687288218880000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_3 : certified 29863778860839 28637009120000 [23, 47] := branch (takeCase row_3_4_2_3_1 (capEnd (by decide)))

private lemma row_3_4_2 : certified 4353955221 3955388000 [19, 23, 47] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase row_3_4_2_3 (capEnd (by decide)))))

private lemma row_3_4_3_1_1 : certified 32345533336809 32282150400000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_3_1_2 : certified 743947266746607 743834548800000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3_1 : certified 1406327536383 1345089600000 [23, 47] := branch (takeCase row_3_4_3_1_1 (takeCase row_3_4_3_1_2 (capEnd (by decide))))

private lemma row_3_4_3_2_1 : certified 614565133399371 614974965120000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3_2 : certified 26720223191277 25623956880000 [23, 47] := branch (takeCase row_3_4_3_2_1 (capEnd (by decide)))

private lemma row_3_4_3 : certified 74017238757 67254480000 [19, 23, 47] := branch (takeCase row_3_4_3_1 (takeCase row_3_4_3_2 (capEnd (by decide))))

private lemma row_3_4_4_1_1 : certified 549874066725753 548802741120000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_4_1 : certified 23907568118511 22866780880000 [23, 47] := branch (takeCase row_3_4_4_1_1 (capEnd (by decide)))

private lemma row_3_4_4 : certified 1258293058869 1143339044000 [19, 23, 47] := branch (takeCase row_3_4_4_1 (capEnd (by decide)))

private lemma row_3_4 : certified 15065589 12884000 [17, 19, 23, 47] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (capEnd (by decide))))))

private lemma row_3_5_1_1_1 : certified 1231144867491 1224502272000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_5_1_1_2 : certified 28316331952293 28214573184000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_1_3 : certified 651275634902739 648986204160000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_1 : certified 53528037717 51020928000 [23, 47] := branch (takeCase row_3_5_1_1_1 (takeCase row_3_5_1_1_2 (takeCase row_3_5_1_1_3 (capEnd (by decide)))))

private lemma row_3_5_1_2_1 : certified 23391752482329 23326768281600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2_2 : certified 538010307093567 537487619155200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 1017032716623 971948678400 [23, 47] := branch (takeCase row_3_5_1_2_1 (takeCase row_3_5_1_2_2 (capEnd (by decide))))

private lemma row_3_5_1_3_1 : certified 444443297164251 443269822464000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_3 : certified 19323621615837 18469575936000 [23, 47] := branch (takeCase row_3_5_1_3_1 (capEnd (by decide)))

private lemma row_3_5_1_4_1 : certified 8444422646120769 8422187851929600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_4 : certified 367148810700903 350924493830400 [23, 47] := branch (takeCase row_3_5_1_4_1 (capEnd (by decide)))

private lemma row_3_5_1 : certified 2817265143 2551046400 [19, 23, 47] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase row_3_5_1_3 (takeCase row_3_5_1_4 (capEnd (by decide))))))

private lemma row_3_5_2_1_1 : certified 20929462747347 20884566528000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_2_1_2 : certified 481377643188981 481215220416000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2_1 : certified 909976641189 870190272000 [23, 47] := branch (takeCase row_3_5_2_1_1 (takeCase row_3_5_2_1_2 (capEnd (by decide))))

private lemma row_3_5_2_2_1 : certified 397659792199593 397850992358400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2_2 : certified 17289556182591 16577124681600 [23, 47] := branch (takeCase row_3_5_2_2_1 (capEnd (by decide)))

private lemma row_3_5_2_3_1 : certified 7555536051792267 7560213083136000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2_3 : certified 328501567469229 315008878464000 [23, 47] := branch (takeCase row_3_5_2_3_1 (capEnd (by decide)))

private lemma row_3_5_2 : certified 47893507431 43509513600 [19, 23, 47] := branch (takeCase row_3_5_2_1 (takeCase row_3_5_2_2 (takeCase row_3_5_2_3 (capEnd (by decide)))))

private lemma row_3_5_3_1_1 : certified 355800866704899 355105658880000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_3_1_2 : certified 8183419934212677 8182226223360000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_3_1 : certified 15469602900213 14796069120000 [23, 47] := branch (takeCase row_3_5_3_1_1 (takeCase row_3_5_3_1_2 (capEnd (by decide))))

private lemma row_3_5_3_2_1 : certified 6760216467393081 6764762801664000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_3_2 : certified 293922455104047 281865116736000 [23, 47] := branch (takeCase row_3_5_3_2_1 (capEnd (by decide)))

private lemma row_3_5_3 : certified 814189626327 739803456000 [19, 23, 47] := branch (takeCase row_3_5_3_1 (takeCase row_3_5_3_2 (capEnd (by decide))))

private lemma row_3_5_4_1_1 : certified 6048614733983283 6036864228864000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_4_1 : certified 262983249303621 251536009536000 [23, 47] := branch (takeCase row_3_5_4_1_1 (capEnd (by decide)))

private lemma row_3_5_4 : certified 13841223647559 12576800476800 [19, 23, 47] := branch (takeCase row_3_5_4_1 (capEnd (by decide)))

private lemma row_3_5 : certified 165721479 141724800 [17, 19, 23, 47] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1_1 : certified 13542593542401 13469531904000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_6_1_1_2 : certified 311479651475223 310360464288000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_1_3 : certified 7164031983930129 7138851909120000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_1 : certified 588808414887 561230496000 [23, 47] := branch (takeCase row_3_6_1_1_1 (takeCase row_3_6_1_1_2 (takeCase row_3_6_1_1_3 (capEnd (by decide)))))

private lemma row_3_6_1_2_1 : certified 257309277305619 256594582771200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_2_2 : certified 5918113378029237 5912366844686400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_2 : certified 11187359882853 10691440948800 [23, 47] := branch (takeCase row_3_6_1_2_1 (takeCase row_3_6_1_2_2 (capEnd (by decide))))

private lemma row_3_6_1_3_1 : certified 4888876268806761 4875970549248000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_3 : certified 212559837774207 203165439552000 [23, 47] := branch (takeCase row_3_6_1_3_1 (capEnd (by decide)))

private lemma row_3_6_1 : certified 30989916573 28061524800 [19, 23, 47] := branch (takeCase row_3_6_1_1 (takeCase row_3_6_1_2 (takeCase row_3_6_1_3 (capEnd (by decide)))))

private lemma row_3_6_2_1_1 : certified 230224090220817 229730349696000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_2_1_2 : certified 5295154075078791 5293370140912000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_2_1 : certified 10009743053079 9572097904000 [23, 47] := branch (takeCase row_3_6_2_1_1 (takeCase row_3_6_2_1_2 (capEnd (by decide))))

private lemma row_3_6_2_2_1 : certified 4374257714195523 4376363161708800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_2_2 : certified 190185118008501 182348465071200 [23, 47] := branch (takeCase row_3_6_2_2_1 (capEnd (by decide)))

private lemma row_3_6_2 : certified 526828581741 478604895200 [19, 23, 47] := branch (takeCase row_3_6_2_1 (takeCase row_3_6_2_2 (capEnd (by decide))))

private lemma row_3_6_3_1_1 : certified 3913809533753889 3906164252160000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_3_1 : certified 170165631902343 162756843840000 [23, 47] := branch (takeCase row_3_6_3_1_1 (capEnd (by decide)))

private lemma row_3_6_3 : certified 8956085889597 8137842192000 [19, 23, 47] := branch (takeCase row_3_6_3_1 (capEnd (by decide)))

private lemma row_3_6 : certified 1822936269 1558973600 [17, 19, 23, 47] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1_1_1 : certified 148968528966411 148164857856000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_7_1_1_2 : certified 3426276166227453 3413965266432000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_7_1_1 : certified 6476892563757 6173535744000 [23, 47] := branch (takeCase row_3_7_1_1_1 (takeCase row_3_7_1_1_2 (capEnd (by decide))))

private lemma row_3_7_1_2_1 : certified 2830402050361809 2822540542156800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_7_1_2 : certified 123060958711383 117605855923200 [23, 47] := branch (takeCase row_3_7_1_2_1 (capEnd (by decide)))

private lemma row_3_7_1 : certified 340889082303 308676787200 [19, 23, 47] := branch (takeCase row_3_7_1_1 (takeCase row_3_7_1_2 (capEnd (by decide))))

private lemma row_3_7_2_1_1 : certified 2532464992428987 2527033964544000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_7_2_1 : certified 110107173583869 105293081856000 [23, 47] := branch (takeCase row_3_7_2_1_1 (capEnd (by decide)))

private lemma row_3_7_2 : certified 5795114399151 5264654092800 [19, 23, 47] := branch (takeCase row_3_7_2_1 (capEnd (by decide)))

private lemma row_3_7 : certified 20052298959 17148710400 [17, 19, 23, 47] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1_1_1 : certified 1638653818630521 1629813443328000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_8_1_1 : certified 71245818201327 67908893472000 [23, 47] := branch (takeCase row_3_8_1_1_1 (capEnd (by decide)))

private lemma row_3_8_1 : certified 3749779905333 3395444673600 [19, 23, 47] := branch (takeCase row_3_8_1_1 (capEnd (by decide)))

private lemma row_3_8 : certified 220575288549 188635815200 [17, 19, 23, 47] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3 : certified 1029 800 [11, 17, 19, 23, 47] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (capEnd (by decide))))))))))

private lemma row_4_1_1_1_1 : certified 588621957 580815360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))))

private lemma row_4_1_1_1_2 : certified 13538305011 13382953920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_1_3 : certified 311381015253 307832140800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_1_4 : certified 7161763350819 7080163439040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_1_5 : certified 164720557068837 162843783298560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_1_6 : certified 3788572812583251 3745407040067520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_1 : certified 25592259 24200640 [23, 47] := branch (takeCase row_4_1_1_1_1 (takeCase row_4_1_1_1_2 (takeCase row_4_1_1_1_3 (takeCase row_4_1_1_1_4 (takeCase row_4_1_1_1_5 (takeCase row_4_1_1_1_6 (capEnd (by decide))))))))

private lemma row_4_1_1_2_1 : certified 11183817183 11064532608 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2_2 : certified 257227795209 254945272176 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2_3 : certified 5916239289807 5864202282240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2_4 : certified 136073503665561 134877113513712 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2_5 : certified 3129690584307903 3102174071837568 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_2 : certified 486252921 461022192 [23, 47] := branch (takeCase row_4_1_1_2_1 (takeCase row_4_1_1_2_2 (takeCase row_4_1_1_2_3 (takeCase row_4_1_1_2_4 (takeCase row_4_1_1_2_5 (capEnd (by decide)))))))

private lemma row_4_1_1_3_1 : certified 212492526477 210255160320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3_2 : certified 4887328108971 4844629319040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3_3 : certified 112408546506333 111435234969600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3_4 : certified 2585396569645659 2563019164932480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_3 : certified 9238805499 8760631680 [23, 47] := branch (takeCase row_4_1_1_3_1 (takeCase row_4_1_1_3_2 (takeCase row_4_1_1_3_3 (takeCase row_4_1_1_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_4_1 : certified 4037358003063 3994877086848 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4_2 : certified 92859234070449 92048626209456 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4_3 : certified 2135762383620327 2117284856029440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_4 : certified 175537304481 166453211952 [23, 47] := branch (takeCase row_4_1_1_4_1 (takeCase row_4_1_1_4_2 (takeCase row_4_1_1_4_3 (capEnd (by decide)))))

private lemma row_4_1_1_5_1 : certified 76709802058197 75902693690880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_5_2 : certified 1764325447338531 1748924567127360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_5 : certified 3335208785139 3162612237120 [23, 47] := branch (takeCase row_4_1_1_5_1 (takeCase row_4_1_1_5_2 (capEnd (by decide))))

private lemma row_4_1_1_6_1 : certified 1457486239105743 1442151209167488 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_6 : certified 63368966917641 60089633715312 [23, 47] := branch (takeCase row_4_1_1_6_1 (capEnd (by decide)))

private lemma row_4_1_1 : certified 1346961 1210032 [19, 23, 47] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase row_4_1_1_5 (takeCase row_4_1_1_6 (capEnd (by decide))))))))

private lemma row_4_1_2_1_1 : certified 10006573269 9906128640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_2_1_2 : certified 230151185187 228253714080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_1_3 : certified 5293477259301 5250248179200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_1_4 : certified 121749976963923 120756120876960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_1_5 : certified 2800249470170229 2777391192925440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_1 : certified 435068403 412755360 [23, 47] := branch (takeCase row_4_1_2_1_1 (takeCase row_4_1_2_1_2 (takeCase row_4_1_2_1_3 (takeCase row_4_1_2_1_4 (takeCase row_4_1_2_1_5 (capEnd (by decide)))))))

private lemma row_4_1_2_2_1 : certified 190124892111 188711750592 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2_2 : certified 4372872518553 4348233253224 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2_3 : certified 100576067926719 100017227813760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2_4 : certified 2313249562314537 2300404102706088 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_2 : certified 8266299657 7862989608 [23, 47] := branch (takeCase row_4_1_2_2_1 (takeCase row_4_1_2_2_2 (takeCase row_4_1_2_2_3 (takeCase row_4_1_2_2_4 (capEnd (by decide))))))

private lemma row_4_1_2_3_1 : certified 3612372950109 3586018567680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_3_2 : certified 83084577852507 82627844496960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3_3 : certified 1910945290607661 1900589840870400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_3 : certified 157059693483 149417440320 [23, 47] := branch (takeCase row_4_1_2_3_1 (takeCase row_4_1_2_3_2 (takeCase row_4_1_2_3_3 (capEnd (by decide)))))

private lemma row_4_1_2_4_1 : certified 68635086052071 68134848092352 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_4_2 : certified 1578606979197633 1569940458127944 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_4 : certified 2984134176177 2838952003848 [23, 47] := branch (takeCase row_4_1_2_4_1 (takeCase row_4_1_2_4_2 (capEnd (by decide))))

private lemma row_4_1_2_5_1 : certified 1304066634989349 1294562609061120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_5 : certified 56698549347363 53940108710880 [23, 47] := branch (takeCase row_4_1_2_5_1 (capEnd (by decide)))

private lemma row_4_1_2 : certified 22898337 20637768 [19, 23, 47] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase row_4_1_2_4 (takeCase row_4_1_2_5 (capEnd (by decide)))))))

private lemma row_4_1_3_1_1 : certified 170111745573 168436454400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_3_1_2 : certified 3912570148179 3881056636800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_3_1_3 : certified 89989113408117 89271320832000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_1_4 : certified 2069749608386691 2053247397321600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_1 : certified 7396162851 7018185600 [23, 47] := branch (takeCase row_4_1_3_1_1 (takeCase row_4_1_3_1_2 (takeCase row_4_1_3_1_3 (takeCase row_4_1_3_1_4 (capEnd (by decide))))))

private lemma row_4_1_3_2_1 : certified 3232123165887 3208714456320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_3_2_2 : certified 74338832815401 73934128931040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2_3 : certified 1709793154754223 1700618661849600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_2 : certified 140527094169 133696435680 [23, 47] := branch (takeCase row_4_1_3_2_1 (takeCase row_4_1_3_2_2 (takeCase row_4_1_3_2_3 (capEnd (by decide)))))

private lemma row_4_1_3_3_1 : certified 61410340151853 60973996492800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_3_2 : certified 1412437823492619 1404942502521600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_3 : certified 2670014789211 2540583187200 [23, 47] := branch (takeCase row_4_1_3_3_1 (takeCase row_4_1_3_3_2 (capEnd (by decide))))

private lemma row_4_1_3_4_1 : certified 1166796462885207 1158514355185920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_4 : certified 50730280995009 48271431466080 [23, 47] := branch (takeCase row_4_1_3_4_1 (capEnd (by decide)))

private lemma row_4_1_3 : certified 389271729 350909280 [19, 23, 47] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (takeCase row_4_1_3_4 (capEnd (by decide))))))

private lemma row_4_1_4_1_1 : certified 2891899674741 2863451992320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_4_1_2 : certified 66513692519043 65978706323040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_1_3 : certified 1529814927937989 1517629555929600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_1 : certified 125734768467 119310499680 [23, 47] := branch (takeCase row_4_1_4_1_1 (takeCase row_4_1_4_1_2 (takeCase row_4_1_4_1_3 (capEnd (by decide)))))

private lemma row_4_1_4_2_1 : certified 54946093820079 54548760453696 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2_2 : certified 1263760157861817 1256894355453912 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 2388960600873 2272865018904 [23, 47] := branch (takeCase row_4_1_4_2_1 (takeCase row_4_1_4_2_2 (capEnd (by decide))))

private lemma row_4_1_4_3_1 : certified 1043975782581501 1036569621219840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_3 : certified 45390251416587 43190400884160 [23, 47] := branch (takeCase row_4_1_4_3_1 (capEnd (by decide)))

private lemma row_4_1_4 : certified 6617619393 5965524984 [19, 23, 47] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase row_4_1_4_3 (capEnd (by decide)))))

private lemma row_4_1_5_1_1 : certified 49162294470597 48678716136960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_5_1_2 : certified 1130732772823731 1121638750989120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5_1 : certified 2137491063939 2028279839040 [23, 47] := branch (takeCase row_4_1_5_1_1 (takeCase row_4_1_5_1_2 (capEnd (by decide))))

private lemma row_4_1_5_2_1 : certified 934083594941343 927329542409088 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5_2 : certified 40612330214841 38638730933712 [23, 47] := branch (takeCase row_4_1_5_2_1 (capEnd (by decide)))

private lemma row_4_1_5 : certified 112499529681 101413991952 [19, 23, 47] := branch (takeCase row_4_1_5_1 (takeCase row_4_1_5_2 (capEnd (by decide))))

private lemma row_4_1_6_1_1 : certified 835759006000149 827538206595840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_6_1 : certified 36337348086963 34480758608160 [23, 47] := branch (takeCase row_4_1_6_1_1 (capEnd (by decide)))

private lemma row_4_1_6 : certified 1912492004577 1724037930408 [19, 23, 47] := branch (takeCase row_4_1_6_1 (capEnd (by decide)))

private lemma row_4_1 : certified 79233 67224 [17, 19, 23, 47] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (capEnd (by decide))))))))

private lemma row_4_2_1_1_1 : certified 6474841527 6437370240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_2_1_1_2 : certified 148921355121 148327739280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_1_3 : certified 3425191167783 3411806227200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_1_4 : certified 78779396859009 78471811449360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_1_5 : certified 1811926127757207 1804851931559040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_1 : certified 281514849 268223760 [23, 47] := branch (takeCase row_4_2_1_1_1 (takeCase row_4_2_1_1_2 (takeCase row_4_2_1_1_3 (takeCase row_4_2_1_1_4 (takeCase row_4_2_1_1_5 (capEnd (by decide)))))))

private lemma row_4_2_1_2_1 : certified 123021989013 122631903072 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2_2 : certified 2829505747299 2825643433284 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2_3 : certified 65078632187877 64994908628160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2_4 : certified 1496808540321171 1494888008110308 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_2 : certified 5348782131 5109662628 [23, 47] := branch (takeCase row_4_2_1_2_1 (takeCase row_4_2_1_2_2 (takeCase row_4_2_1_2_3 (takeCase row_4_2_1_2_4 (capEnd (by decide))))))

private lemma row_4_2_1_3_1 : certified 2337417791247 2330328026880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_3_2 : certified 53760609198681 53694641619360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3_3 : certified 1236494011569663 1235073854246400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_3 : certified 101626860489 97097001120 [23, 47] := branch (takeCase row_4_2_1_3_1 (takeCase row_4_2_1_3_2 (takeCase row_4_2_1_3_3 (capEnd (by decide)))))

private lemma row_4_2_1_4_1 : certified 44410938033693 44276554379232 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_4_2 : certified 1021451574774939 1020205607154804 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_4 : certified 1930910349291 1844856432468 [23, 47] := branch (takeCase row_4_2_1_4_1 (takeCase row_4_2_1_4_2 (capEnd (by decide))))

private lemma row_4_2_1_5_1 : certified 843807822640167 841254855073920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_5 : certified 36687296636529 35052285628080 [23, 47] := branch (takeCase row_4_2_1_5_1 (capEnd (by decide)))

private lemma row_4_2_1 : certified 14816571 13411188 [19, 23, 47] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (takeCase row_4_2_1_5 (capEnd (by decide)))))))

private lemma row_4_2_2_1_1 : certified 110072305959 109792925760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_1_2 : certified 2531663037057 2529811997720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_1_3 : certified 58228249852311 58190250652800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_1_4 : certified 1339249746603153 1338380339719640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_1 : certified 4785752433 4574705240 [23, 47] := branch (takeCase row_4_2_2_1_1 (takeCase row_4_2_2_1_2 (takeCase row_4_2_2_1_3 (takeCase row_4_2_2_1_4 (capEnd (by decide))))))

private lemma row_4_2_2_2_1 : certified 2091373813221 2091555235728 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_2_2 : certified 48101597704083 48192918556566 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2_3 : certified 1106336747193909 1108524274935840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_2 : certified 90929296227 87148134822 [23, 47] := branch (takeCase row_4_2_2_2_1 (takeCase row_4_2_2_2_2 (takeCase row_4_2_2_2_3 (capEnd (by decide)))))

private lemma row_4_2_2_3_1 : certified 39736102451199 39745039125120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_3_2 : certified 913930356377577 915791943174640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_3 : certified 1727656628313 1656043296880 [23, 47] := branch (takeCase row_4_2_2_3_1 (takeCase row_4_2_2_3_2 (capEnd (by decide))))

private lemma row_4_2_2_4_1 : certified 754985946572781 755161233023568 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_4 : certified 32825475937947 31465051375982 [23, 47] := branch (takeCase row_4_2_2_4_1 (capEnd (by decide)))

private lemma row_4_2_2 : certified 251881707 228735262 [19, 23, 47] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase row_4_2_2_4 (capEnd (by decide))))))

private lemma row_4_2_3_1_1 : certified 1871229201303 1866837369600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_3_1_2 : certified 43038271629969 43015044391200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_1_3 : certified 989880247489287 989423805888000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_1 : certified 81357791361 77784890400 [23, 47] := branch (takeCase row_4_2_3_1_1 (takeCase row_4_2_3_1_2 (takeCase row_4_2_3_1_3 (capEnd (by decide)))))

private lemma row_4_2_3_2_1 : certified 35553354824757 35563251890880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2_2 : certified 817727160969411 819436595652360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 1545798035859 1481802162120 [23, 47] := branch (takeCase row_4_2_3_2_1 (takeCase row_4_2_3_2_2 (capEnd (by decide))))

private lemma row_4_2_3_3_1 : certified 675513741670383 675795127795200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_3 : certified 29370162681321 28158130324800 [23, 47] := branch (takeCase row_4_2_3_3_1 (capEnd (by decide)))

private lemma row_4_2_3 : certified 4281989019 3889244520 [19, 23, 47] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase row_4_2_3_3 (capEnd (by decide)))))

private lemma row_4_2_4_1_1 : certified 31810896422151 31736592914880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_4_1_2 : certified 731650617709473 731263995080360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4_1 : certified 1383082453137 1322358038120 [23, 47] := branch (takeCase row_4_2_4_1_1 (takeCase row_4_2_4_1_2 (capEnd (by decide))))

private lemma row_4_2_4_2_1 : certified 604407032020869 604582095028464 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4_2 : certified 26278566609603 25190920626186 [23, 47] := branch (takeCase row_4_2_4_2_1 (capEnd (by decide)))

private lemma row_4_2_4 : certified 72793813323 66117901906 [19, 23, 47] := branch (takeCase row_4_2_4_1 (takeCase row_4_2_4_2 (capEnd (by decide))))

private lemma row_4_2_5_1_1 : certified 540785239176567 539522437184640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_5_1 : certified 23512401703329 22480101549360 [23, 47] := branch (takeCase row_4_2_5_1_1 (capEnd (by decide)))

private lemma row_4_2_5 : certified 1237494826491 1124005077468 [19, 23, 47] := branch (takeCase row_4_2_5_1 (capEnd (by decide)))

private lemma row_4_2 : certified 871563 745066 [17, 19, 23, 47] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (capEnd (by decide)))))))

private lemma row_4_3_1_1_1 : certified 71223256797 70859473920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_3_1_1_2 : certified 1638134906331 1632720378240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_1_3 : certified 37677102845613 37555521177600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_1_4 : certified 866573365449099 863779939562880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_1 : certified 3096663339 2952478080 [23, 47] := branch (takeCase row_4_3_1_1_1 (takeCase row_4_3_1_1_2 (takeCase row_4_3_1_1_3 (takeCase row_4_3_1_1_4 (capEnd (by decide))))))

private lemma row_4_3_1_2_1 : certified 1353241879143 1349872978176 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2_2 : certified 31124563220289 31103323205472 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2_3 : certified 715864954066647 715432678433280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_2 : certified 58836603441 56244707424 [23, 47] := branch (takeCase row_4_3_1_2_1 (takeCase row_4_3_1_2_2 (takeCase row_4_3_1_2_3 (capEnd (by decide)))))

private lemma row_4_3_1_3_1 : certified 25711595703717 25651129559040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3_2 : certified 591366701185491 591044776922880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_3 : certified 1117895465379 1068797064960 [23, 47] := branch (takeCase row_4_3_1_3_1 (takeCase row_4_3_1_3_2 (capEnd (by decide))))

private lemma row_4_3_1_4_1 : certified 488520318370623 487375004595456 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_4 : certified 21240013842201 20307291858144 [23, 47] := branch (takeCase row_4_3_1_4_1 (capEnd (by decide)))

private lemma row_4_3_1 : certified 162982281 147623904 [19, 23, 47] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase row_4_3_1_4 (capEnd (by decide))))))

private lemma row_4_3_2_1_1 : certified 1210795365549 1208547694080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_2_1_2 : certified 27848293407627 27846953117760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_1_3 : certified 640510748375421 640530277862400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_1 : certified 52643276763 50356153920 [23, 47] := branch (takeCase row_4_3_2_1_1 (takeCase row_4_3_2_1_2 (takeCase row_4_3_2_1_3 (capEnd (by decide)))))

private lemma row_4_3_2_2_1 : certified 23005111945431 23022833572224 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2_2 : certified 529117574744913 530484456893328 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 1000222258497 959284732176 [23, 47] := branch (takeCase row_4_3_2_2_1 (takeCase row_4_3_2_2_2 (capEnd (by decide))))

private lemma row_4_3_2_3_1 : certified 437097126963189 437494265256960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_3 : certified 19004222911443 18228927719040 [23, 47] := branch (takeCase row_4_3_2_3_1 (capEnd (by decide)))

private lemma row_4_3_2_4_1 : certified 8304845412300591 8312451467266944 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_4 : certified 361080235317417 346352144469456 [23, 47] := branch (takeCase row_4_3_2_4_1 (capEnd (by decide)))

private lemma row_4_3_2 : certified 2770698777 2517807696 [19, 23, 47] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase row_4_3_2_3 (takeCase row_4_3_2_4 (capEnd (by decide))))))

private lemma row_4_3_3_1_1 : certified 20583521214333 20549247436800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_3_1_2 : certified 473420987929659 473488909689600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3_1 : certified 894935704971 856218643200 [23, 47] := branch (takeCase row_4_3_3_1_1 (takeCase row_4_3_3_1_2 (capEnd (by decide))))

private lemma row_4_3_3_2_1 : certified 391086903072327 391463163671040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3_2 : certified 17003778394449 16310965152960 [23, 47] := branch (takeCase row_4_3_3_2_1 (capEnd (by decide)))

private lemma row_4_3_3_3_1 : certified 7430651158374213 7438827572121600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3_3 : certified 323071789494531 309951148838400 [23, 47] := branch (takeCase row_4_3_3_3_1 (capEnd (by decide)))

private lemma row_4_3_3 : certified 47101879209 42810932160 [19, 23, 47] := branch (takeCase row_4_3_3_1 (takeCase row_4_3_3_2 (takeCase row_4_3_3_3 (capEnd (by decide)))))

private lemma row_4_3_4_1_1 : certified 349919860643661 349341143063040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_4_1_2 : certified 8048156794804203 8049402171410880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_4_1 : certified 15213906984507 14555880960960 [23, 47] := branch (takeCase row_4_3_4_1_1 (takeCase row_4_3_4_1_2 (capEnd (by decide))))

private lemma row_4_3_4_2_1 : certified 6648477352229559 6654948775350912 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_4_2 : certified 289064232705633 277289532306288 [23, 47] := branch (takeCase row_4_3_4_2_1 (capEnd (by decide)))

private lemma row_4_3_4 : certified 800731946553 727794048048 [19, 23, 47] := branch (takeCase row_4_3_4_1 (takeCase row_4_3_4_2 (capEnd (by decide))))

private lemma row_4_3_5_1_1 : certified 5948637630942237 5938803368709120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_5_1 : certified 258636418736619 247450140362880 [23, 47] := branch (takeCase row_4_3_5_1_1 (capEnd (by decide)))

private lemma row_4_3_5 : certified 13612443091401 12372507018144 [19, 23, 47] := branch (takeCase row_4_3_5_1 (capEnd (by decide)))

private lemma row_4_3 : certified 9587193 8201328 [17, 19, 23, 47] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1_1 : certified 783455824767 779502614400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_4_1_1_2 : certified 18019483969641 17961039406800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_1_3 : certified 414448131301743 413136385632000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_1 : certified 34063296729 32479275600 [23, 47] := branch (takeCase row_4_4_1_1_1 (takeCase row_4_4_1_1_2 (takeCase row_4_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_4_1_2_1 : certified 14885660670573 14849524804320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2_2 : certified 342370195423179 342157800699540 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2_3 : certified 7874514494733117 7870248146289600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 647202637851 618730200180 [23, 47] := branch (takeCase row_4_4_1_2_1 (takeCase row_4_4_1_2_2 (takeCase row_4_4_1_2_3 (capEnd (by decide)))))

private lemma row_4_4_1_3_1 : certified 282827552740887 282179946412800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_3_2 : certified 6505033713040401 6501896265261600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_3 : certified 12296850119169 11757497767200 [23, 47] := branch (takeCase row_4_4_1_3_1 (takeCase row_4_4_1_3_2 (capEnd (by decide))))

private lemma row_4_4_1_4_1 : certified 5373723502076853 5361457956973920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_4 : certified 233640152264211 223394081540580 [23, 47] := branch (takeCase row_4_4_1_4_1 (capEnd (by decide)))

private lemma row_4_4_1 : certified 1792805091 1623963780 [19, 23, 47] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase row_4_4_1_3 (takeCase row_4_4_1_4 (capEnd (by decide))))))

private lemma row_4_4_2_1_1 : certified 13318749021039 13294850145600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_2_1_2 : certified 306331227483897 306335505438200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_1_3 : certified 7045618232129631 7046270577168000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_1 : certified 579076044393 553952089400 [23, 47] := branch (takeCase row_4_4_2_1_1 (takeCase row_4_4_2_1_2 (takeCase row_4_4_2_1_3 (capEnd (by decide)))))

private lemma row_4_4_2_2_1 : certified 253056231399741 253266895273680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_2_2 : certified 5820293322194043 5835691378597710 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_2 : certified 11002444843467 10552787303070 [23, 47] := branch (takeCase row_4_4_2_2_1 (takeCase row_4_4_2_2_2 (capEnd (by decide))))

private lemma row_4_4_2_3_1 : certified 4808068396595079 4812735752707200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_3 : certified 209046452025873 200530656362800 [23, 47] := branch (takeCase row_4_4_2_3_1 (capEnd (by decide)))

private lemma row_4_4_2 : certified 30477686547 27697604470 [19, 23, 47] := branch (takeCase row_4_4_2_1 (takeCase row_4_4_2_2 (takeCase row_4_4_2_3 (capEnd (by decide)))))

private lemma row_4_4_3_1_1 : certified 226418733357663 226055758176000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_3_1_2 : certified 5207630867226249 5208701427972000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_3_1 : certified 9844292754681 9418989924000 [23, 47] := branch (takeCase row_4_4_3_1_1 (takeCase row_4_4_3_1_2 (capEnd (by decide))))

private lemma row_4_4_3_2_1 : certified 4301955933795597 4306362193252800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_3_2 : certified 187041562338939 179431758052200 [23, 47] := branch (takeCase row_4_4_3_2_1 (capEnd (by decide)))

private lemma row_4_4_3 : certified 518120671299 470949496200 [19, 23, 47] := branch (takeCase row_4_4_3_1 (takeCase row_4_4_3_2 (capEnd (by decide))))

private lemma row_4_4_4_1_1 : certified 3849118467080271 3842991194692800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_4_1 : certified 167352976829577 160124633112200 [23, 47] := branch (takeCase row_4_4_4_1_1 (capEnd (by decide)))

private lemma row_4_4_4 : certified 8808051412083 8006231655610 [19, 23, 47] := branch (takeCase row_4_4_4_1 (capEnd (by decide)))

private lemma row_4_4 : certified 105459123 90220210 [17, 19, 23, 47] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1_1 : certified 8618014072437 8574577159680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_5_1_1_2 : certified 198214323666051 197572548720960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_1_3 : certified 4558929444319173 4544525894630400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_1 : certified 374696264019 357274048320 [23, 47] := branch (takeCase row_4_5_1_1_1 (takeCase row_4_5_1_1_2 (takeCase row_4_5_1_1_3 (capEnd (by decide)))))

private lemma row_4_5_1_2_1 : certified 163742267376303 163345694891904 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_5_1_2_2 : certified 3766072149654969 3763757053134288 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_2 : certified 7119229016361 6806070620496 [23, 47] := branch (takeCase row_4_5_1_2_1 (takeCase row_4_5_1_2_2 (capEnd (by decide))))

private lemma row_4_5_1_3_1 : certified 3111103080149757 3103996931804160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_3 : certified 135265351310859 129333205491840 [23, 47] := branch (takeCase row_4_5_1_3_1 (capEnd (by decide)))

private lemma row_4_5_1 : certified 19720856001 17863702416 [19, 23, 47] := branch (takeCase row_4_5_1_1 (takeCase row_4_5_1_2 (takeCase row_4_5_1_3 (capEnd (by decide)))))

private lemma row_4_5_2_1_1 : certified 146506239231429 146244177112320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_5_2_1_2 : certified 3369643502322867 3369709580963040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_2_1 : certified 6369836488323 6093507379680 [23, 47] := branch (takeCase row_4_5_2_1_1 (takeCase row_4_5_2_1_2 (capEnd (by decide))))

private lemma row_4_5_2_2_1 : certified 2783618545397151 2785951573989696 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_2_2 : certified 121026893278137 116081315582904 [23, 47] := branch (takeCase row_4_5_2_2_1 (capEnd (by decide)))

private lemma row_4_5_2 : certified 335254552017 304675368984 [19, 23, 47] := branch (takeCase row_4_5_2_1 (takeCase row_4_5_2_2 (capEnd (by decide))))

private lemma row_4_5_3_1_1 : certified 2490606066934293 2486627376307200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_3_1 : certified 108287220301491 103609474012800 [23, 47] := branch (takeCase row_4_5_3_1_1 (capEnd (by decide)))

private lemma row_4_5_3 : certified 5699327384289 5180473700640 [19, 23, 47] := branch (takeCase row_4_5_3_1 (capEnd (by decide)))

private lemma row_4_5 : certified 1160050353 992427912 [17, 19, 23, 47] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1_1_1 : certified 94798154796807 94320397157760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_6_1_1_2 : certified 2180357560326561 2173299151176720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_6_1_1 : certified 4121658904209 3930016548240 [23, 47] := branch (takeCase row_4_6_1_1_1 (takeCase row_4_6_1_1_2 (capEnd (by decide))))

private lemma row_4_6_1_2_1 : certified 1801164941139333 1796803565855328 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_6_1_2 : certified 78311519179971 74866815243972 [23, 47] := branch (takeCase row_4_6_1_2_1 (capEnd (by decide)))

private lemma row_4_6_1 : certified 216929416011 196500827412 [19, 23, 47] := branch (takeCase row_4_6_1_1 (takeCase row_4_6_1_2 (capEnd (by decide))))

private lemma row_4_6_2_1_1 : certified 1611568631545719 1608686773746240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_6_2_1 : certified 70068201371553 67028615572760 [23, 47] := branch (takeCase row_4_6_2_1_1 (capEnd (by decide)))

private lemma row_4_6_2 : certified 3687800072187 3351430778638 [19, 23, 47] := branch (takeCase row_4_6_2_1 (capEnd (by decide)))

private lemma row_4_6 : certified 12760553883 10916712634 [17, 19, 23, 47] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1_1_1 : certified 1042779702764877 1037524417136640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_7_1_1 : certified 45338247946299 43230184047360 [23, 47] := branch (takeCase row_4_7_1_1_1 (capEnd (by decide)))

private lemma row_4_7_1 : certified 2386223576121 2161509202368 [19, 23, 47] := branch (takeCase row_4_7_1_1 (capEnd (by decide)))

private lemma row_4_7 : certified 140366092713 120083844576 [17, 19, 23, 47] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4 : certified 7203 5602 [11, 17, 19, 23, 47] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (capEnd (by decide)))))))))

private lemma row_5_1_1_1_1 : certified 4120353699 4065914880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_1_1_2 : certified 94768135077 93685455360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_1_3 : certified 2179667106771 2154934886400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_1_4 : certified 50132343455733 49563671800320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_1_5 : certified 1153043899481859 1139964620820480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_1 : certified 179145813 169413120 [23, 47] := branch (takeCase row_5_1_1_1_1 (takeCase row_5_1_1_1_2 (takeCase row_5_1_1_1_3 (takeCase row_5_1_1_1_4 (takeCase row_5_1_1_1_5 (capEnd (by decide)))))))

private lemma row_5_1_1_2_1 : certified 78286720281 77455678464 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_1_2_2 : certified 1800594566463 1784707924608 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2_3 : certified 41413675028649 41051509585920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2_4 : certified 952514525658927 944187947796096 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_2 : certified 3403770447 3227319936 [23, 47] := branch (takeCase row_5_1_1_2_1 (takeCase row_5_1_1_2_2 (takeCase row_5_1_1_2_3 (takeCase row_5_1_1_2_4 (capEnd (by decide))))))

private lemma row_5_1_1_3_1 : certified 1487447685339 1471861186560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_3_2 : certified 34211296762797 33914134840320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3_3 : certified 786859825544331 780086428876800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_3 : certified 64671638493 61327549440 [23, 47] := branch (takeCase row_5_1_1_3_1 (takeCase row_5_1_1_3_2 (takeCase row_5_1_1_3_3 (capEnd (by decide)))))

private lemma row_5_1_1_4_1 : certified 28261506021441 27965565840384 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_4_2 : certified 650014638493143 644373246238848 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_4 : certified 1228761131367 1165231910016 [23, 47] := branch (takeCase row_5_1_1_4_1 (takeCase row_5_1_1_4_2 (capEnd (by decide))))

private lemma row_5_1_1_5_1 : certified 536968614407379 531345954263040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_5 : certified 23346461495973 22139414760960 [23, 47] := branch (takeCase row_5_1_1_5_1 (capEnd (by decide)))

private lemma row_5_1_1 : certified 9428727 8470656 [19, 23, 47] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase row_5_1_1_5 (capEnd (by decide)))))))

private lemma row_5_1_2_1_1 : certified 70046012883 69346437120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_2_1_2 : certified 1611058296309 1597857488640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_1_3 : certified 37054340815107 36753611673600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_1_4 : certified 852249838747461 845335957927680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_1 : certified 3045478821 2889434880 [23, 47] := branch (takeCase row_5_1_2_1_1 (takeCase row_5_1_2_1_2 (takeCase row_5_1_2_1_3 (takeCase row_5_1_2_1_4 (capEnd (by decide))))))

private lemma row_5_1_2_2_1 : certified 1330874244777 1321049627136 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_2_2 : certified 30610107629871 30439185158592 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2_3 : certified 704032475487033 700156302382080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_2 : certified 57864097599 55043734464 [23, 47] := branch (takeCase row_5_1_2_2_1 (takeCase row_5_1_2_2_2 (takeCase row_5_1_2_2_3 (capEnd (by decide)))))

private lemma row_5_1_2_3_1 : certified 25286610650763 25103410237440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3_2 : certified 581592044967549 578424410887680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 1099417854381 1045975426560 [23, 47] := branch (takeCase row_5_1_2_3_1 (takeCase row_5_1_2_3_2 (capEnd (by decide))))

private lemma row_5_1_2_4_1 : certified 480445602364497 476968261833216 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_4 : certified 20888939233239 19873677576384 [23, 47] := branch (takeCase row_5_1_2_4_1 (capEnd (by decide)))

private lemma row_5_1_2 : certified 160288359 144471744 [19, 23, 47] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase row_5_1_2_4 (capEnd (by decide))))))

private lemma row_5_1_3_1_1 : certified 1190782219011 1179115315200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_3_1_2 : certified 27387991037253 27168782054400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_1_3 : certified 629923793856819 624931117056000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_1 : certified 51773139957 49129804800 [23, 47] := branch (takeCase row_5_1_3_1_1 (takeCase row_5_1_3_1_2 (takeCase row_5_1_3_1_3 (capEnd (by decide)))))

private lemma row_5_1_3_2_1 : certified 22624862161209 22462146754560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2_2 : certified 520371829707807 517565298136320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 983689659183 935922781440 [23, 47] := branch (takeCase row_5_1_3_2_1 (takeCase row_5_1_3_2_2 (capEnd (by decide))))

private lemma row_5_1_3_3_1 : certified 429872381062971 426839744102400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_3 : certified 18690103524477 17784989337600 [23, 47] := branch (takeCase row_5_1_3_3_1 (capEnd (by decide)))

private lemma row_5_1_3_4_1 : certified 8167575240196449 8110014093711360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_4 : certified 355111966965063 337917253904640 [23, 47] := branch (takeCase row_5_1_3_4_1 (capEnd (by decide)))

private lemma row_5_1_3 : certified 2724902103 2456490240 [19, 23, 47] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase row_5_1_3_3 (takeCase row_5_1_3_4 (capEnd (by decide))))))

private lemma row_5_1_4_1_1 : certified 20243297723187 20045186242560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_1_4_1_2 : certified 465595847633301 461874499672320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4_1 : certified 880143379269 835216093440 [23, 47] := branch (takeCase row_5_1_4_1_1 (takeCase row_5_1_4_1_2 (capEnd (by decide))))

private lemma row_5_1_4_2_1 : certified 384622656740553 381860797920768 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4_2_2 : certified 8846321105032719 8798709218757696 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4_2 : certified 16722724206111 15910866580032 [23, 47] := branch (takeCase row_5_1_4_2_1 (takeCase row_5_1_4_2_2 (capEnd (by decide))))

private lemma row_5_1_4_3_1 : certified 7307830478070507 7256357419806720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4_3 : certified 317731759916109 302348225825280 [23, 47] := branch (takeCase row_5_1_4_3_1 (capEnd (by decide)))

private lemma row_5_1_4 : certified 46323335751 41760804672 [19, 23, 47] := branch (takeCase row_5_1_4_1 (takeCase row_5_1_4_2 (takeCase row_5_1_4_3 (capEnd (by decide)))))

private lemma row_5_1_5_1_1 : certified 344136061294179 340768392007680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_5_1_2 : certified 7915129409766117 7851871699176960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_5_1 : certified 14962437447573 14198683000320 [23, 47] := branch (takeCase row_5_1_5_1_1 (takeCase row_5_1_5_1_2 (capEnd (by decide))))

private lemma row_5_1_5_2_1 : certified 6538585164589401 6491637867746304 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_5_2 : certified 284286311503887 270484911156096 [23, 47] := branch (takeCase row_5_1_5_2_1 (capEnd (by decide)))

private lemma row_5_1_5 : certified 787496707767 709934150016 [19, 23, 47] := branch (takeCase row_5_1_5_1 (takeCase row_5_1_5_2 (capEnd (by decide))))

private lemma row_5_1_6_1_1 : certified 5850313042001043 5793062890014720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_6_1 : certified 254361436608741 241377620417280 [23, 47] := branch (takeCase row_5_1_6_1_1 (capEnd (by decide)))

private lemma row_5_1_6 : certified 13387444032039 12068881020864 [19, 23, 47] := branch (takeCase row_5_1_6_1 (capEnd (by decide)))

private lemma row_5_1 : certified 554631 470592 [17, 19, 23, 47] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1_1 : certified 45323890689 45063889920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_5_2_1_1_2 : certified 1042449485847 1038347130240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_1_3 : certified 23976338174481 23883861657600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_1_4 : certified 551455778013063 549330695786880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_1 : certified 1970603943 1877662080 [23, 47] := branch (takeCase row_5_2_1_1_1 (takeCase row_5_2_1_1_2 (takeCase row_5_2_1_1_3 (takeCase row_5_2_1_1_4 (capEnd (by decide))))))

private lemma row_5_2_1_2_1 : certified 861153923091 858467102976 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2_2 : certified 19806540231093 19780512831072 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2_3 : certified 455550425315139 454987564577280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_2 : certified 37441474917 35769462624 [23, 47] := branch (takeCase row_5_2_1_2_1 (takeCase row_5_2_1_2_2 (takeCase row_5_2_1_2_3 (capEnd (by decide)))))

private lemma row_5_2_1_3_1 : certified 16361924538729 16313128151040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3_2 : certified 376324264390767 375881661146880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3_3 : certified 8655458080987641 8645957920051200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 711388023423 679713672960 [23, 47] := branch (takeCase row_5_2_1_3_1 (takeCase row_5_2_1_3_2 (takeCase row_5_2_1_3_3 (capEnd (by decide)))))

private lemma row_5_2_1_4_1 : certified 310876566235851 309951688064256 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_4_2 : certified 7150161023424573 7141803479147232 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_4 : certified 13516372445037 12914653669344 [23, 47] := branch (takeCase row_5_2_1_4_1 (takeCase row_5_2_1_4_2 (capEnd (by decide))))

private lemma row_5_2_1_5_1 : certified 5906654758481169 5889084326415360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_5 : certified 256811076455703 245378513600640 [23, 47] := branch (takeCase row_5_2_1_5_1 (capEnd (by decide)))

private lemma row_5_2_1 : certified 103715997 93883104 [19, 23, 47] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase row_5_2_1_4 (takeCase row_5_2_1_5 (capEnd (by decide)))))))

private lemma row_5_2_2_1_1 : certified 770506141713 768589678080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_2_1_2 : certified 17721641259399 17709587165760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_1_3 : certified 407597748966177 407352529382400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_1 : certified 33500267031 32024569920 [23, 47] := branch (takeCase row_5_2_2_1_1 (takeCase row_5_2_2_1_2 (takeCase row_5_2_2_1_3 (capEnd (by decide)))))

private lemma row_5_2_2_2_1 : certified 14639616692547 14641633367424 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2_2 : certified 336711183928581 337367635507728 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2_3 : certified 7744357230357363 7760065684734720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 636505073589 610068056976 [23, 47] := branch (takeCase row_5_2_2_2_1 (takeCase row_5_2_2_2_2 (takeCase row_5_2_2_2_3 (capEnd (by decide)))))

private lemma row_5_2_2_3_1 : certified 278152717158393 278229463464960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_3_2 : certified 6397512494643039 6410870554005120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_3 : certified 12093596398191 11592894311040 [23, 47] := branch (takeCase row_5_2_2_3_1 (takeCase row_5_2_2_3_2 (capEnd (by decide))))

private lemma row_5_2_2_4_1 : certified 5284901626009467 5286398235318144 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_4 : certified 229778331565629 220266593138256 [23, 47] := branch (takeCase row_5_2_2_4_1 (capEnd (by decide)))

private lemma row_5_2_2 : certified 1763171949 1601228496 [19, 23, 47] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase row_5_2_2_3 (takeCase row_5_2_2_4 (capEnd (by decide))))))

private lemma row_5_2_3_1_1 : certified 13098604409121 13068528076800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_3_1_2 : certified 301267901409783 301120667769600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_1_3 : certified 6929161732425009 6926319880704000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_1 : certified 569504539527 544522003200 [23, 47] := branch (takeCase row_5_2_3_1_1 (takeCase row_5_2_3_1_2 (takeCase row_5_2_3_1_3 (capEnd (by decide)))))

private lemma row_5_2_3_2_1 : certified 248873483773299 248955459863040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_2_2 : certified 5724090126785877 5736348721010880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_2 : certified 10820586251013 10373144160960 [23, 47] := branch (takeCase row_5_2_3_2_1 (takeCase row_5_2_3_2_2 (capEnd (by decide))))

private lemma row_5_2_3_3_1 : certified 4728596191692681 4730807163801600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_3 : certified 205591138769247 197116965158400 [23, 47] := branch (takeCase row_5_2_3_3_1 (capEnd (by decide)))

private lemma row_5_2_3 : certified 29973923133 27226100160 [19, 23, 47] := branch (takeCase row_5_2_3_1 (takeCase row_5_2_3_2 (takeCase row_5_2_3_3 (capEnd (by decide)))))

private lemma row_5_2_4_1_1 : certified 222676274955057 222167480855040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_4_1_2 : certified 5121554323966311 5119109038034880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_4_1 : certified 9681577171959 9256978368960 [23, 47] := branch (takeCase row_5_2_4_1_1 (takeCase row_5_2_4_1_2 (capEnd (by decide))))

private lemma row_5_2_4_2_1 : certified 4230849224146083 4232290510288512 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_4_2 : certified 183949966267221 176345437928688 [23, 47] := branch (takeCase row_5_2_4_2_1 (capEnd (by decide)))

private lemma row_5_2_4 : certified 509556693261 462848918448 [19, 23, 47] := branch (takeCase row_5_2_4_1 (takeCase row_5_2_4_2 (capEnd (by decide))))

private lemma row_5_2_5_1_1 : certified 3785496674235969 3776849678085120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_5_1 : certified 164586811923303 157368736586880 [23, 47] := branch (takeCase row_5_2_5_1_1 (capEnd (by decide)))

private lemma row_5_2_5 : certified 8662463785437 7868436829344 [19, 23, 47] := branch (takeCase row_5_2_5_1 (capEnd (by decide)))

private lemma row_5_2 : certified 6100941 5215728 [17, 19, 23, 47] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1_1 : certified 498562797579 496041615360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_3_1_1_2 : certified 11466944344317 11429625553920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_1_3 : certified 263739719919291 262902056140800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_1_4 : certified 6066013558143693 6046767959639040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_1 : certified 21676643373 20668400640 [23, 47] := branch (takeCase row_5_3_1_1_1 (takeCase row_5_3_1_1_2 (takeCase row_5_3_1_1_3 (takeCase row_5_3_1_1_4 (capEnd (by decide))))))

private lemma row_5_3_1_2_1 : certified 9472693154001 9449592772608 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2_2 : certified 217871942542023 217734366802176 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2_3 : certified 5011054678466529 5008284169482240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 411856224087 393733032192 [23, 47] := branch (takeCase row_5_3_1_2_1 (takeCase row_5_3_1_2_2 (takeCase row_5_3_1_2_3 (capEnd (by decide)))))

private lemma row_5_3_1_3_1 : certified 179981169926019 179567064760320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_3_2 : certified 4139566908298437 4137524450519040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_3 : certified 7825268257653 7481961031680 [23, 47] := branch (takeCase row_5_3_1_3_1 (takeCase row_5_3_1_3_2 (capEnd (by decide))))

private lemma row_5_3_1_4_1 : certified 3419642228594361 3411799032526848 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_4 : certified 148680096895407 142158293021952 [23, 47] := branch (takeCase row_5_3_1_4_1 (capEnd (by decide)))

private lemma row_5_3_1 : certified 1140875967 1033420032 [19, 23, 47] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase row_5_3_1_3 (takeCase row_5_3_1_4 (capEnd (by decide))))))

private lemma row_5_3_2_1_1 : certified 8475567558843 8460265328640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_2_1_2 : certified 194938053853389 194938613614080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_1_3 : certified 4483575238627947 4483940624179200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_1 : certified 368502937341 352511055360 [23, 47] := branch (takeCase row_5_3_2_1_1 (takeCase row_5_3_2_1_2 (takeCase row_5_3_2_1_3 (capEnd (by decide)))))

private lemma row_5_3_2_2_1 : certified 161035783618017 161168054510592 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_2_2_2 : certified 3703823023214391 3713580589348224 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_2 : certified 7001555809479 6715335604608 [23, 47] := branch (takeCase row_5_3_2_2_1 (takeCase row_5_3_2_2_2 (capEnd (by decide))))

private lemma row_5_3_2_3_1 : certified 3059679888742323 3062616048967680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_3 : certified 133029560380101 127609002040320 [23, 47] := branch (takeCase row_5_3_2_3_1 (capEnd (by decide)))

private lemma row_5_3_2 : certified 19394891439 17625552768 [19, 23, 47] := branch (takeCase row_5_3_2_1 (takeCase row_5_3_2_2 (takeCase row_5_3_2_3 (capEnd (by decide)))))

private lemma row_5_3_3_1_1 : certified 144084648500331 143852068454400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_3_1_2 : certified 3313946915507613 3314591410636800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_3_1 : certified 6264549934797 5993836185600 [23, 47] := branch (takeCase row_5_3_3_1_1 (takeCase row_5_3_3_1_2 (capEnd (by decide))))

private lemma row_5_3_3_2_1 : certified 2737608321506289 2740381904056320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_3_2 : certified 119026448761143 114182579335680 [23, 47] := branch (takeCase row_5_3_3_2_1 (capEnd (by decide)))

private lemma row_5_3_3 : certified 329713154463 299691809280 [19, 23, 47] := branch (takeCase row_5_3_3_1 (takeCase row_5_3_3_2 (capEnd (by decide))))

private lemma row_5_3_4_1_1 : certified 2449439024505627 2445512721592320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_4_1 : certified 106497348891549 101896363399680 [23, 47] := branch (takeCase row_5_3_4_1_1 (capEnd (by decide)))

private lemma row_5_3_4 : certified 5605123625871 5094818169984 [19, 23, 47] := branch (takeCase row_5_3_4_1 (capEnd (by decide)))

private lemma row_5_3 : certified 67110351 57412224 [17, 19, 23, 47] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1_1 : certified 5484190773369 5456796595200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_1_1_2 : certified 126136387787487 125733688214400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_1_1_3 : certified 2901136919112201 2892102195456000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_1 : certified 238443077103 227366524800 [23, 47] := branch (takeCase row_5_4_1_1_1 (takeCase row_5_4_1_1_2 (takeCase row_5_4_1_1_3 (capEnd (by decide)))))

private lemma row_5_4_1_2_1 : certified 104199624694011 103951975138560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_1_2_2 : certified 2396591367962253 2395226760484320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_2 : certified 4530418464957 4331332297440 [23, 47] := branch (takeCase row_5_4_1_2_1 (takeCase row_5_4_1_2_2 (capEnd (by decide))))

private lemma row_5_4_1_3_1 : certified 1979792869186209 1975360367462400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_3 : certified 86077950834183 82306681977600 [23, 47] := branch (takeCase row_5_4_1_3_1 (capEnd (by decide)))

private lemma row_5_4_1 : certified 12549635637 11368326240 [19, 23, 47] := branch (takeCase row_5_4_1_1 (takeCase row_5_4_1_2 (takeCase row_5_4_1_3 (capEnd (by decide)))))

private lemma row_5_4_2_1_1 : certified 93231243147273 93068697484800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_2_1_2 : certified 2144318592387279 2144457904545600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_2_1 : certified 4053532310751 3877862395200 [23, 47] := branch (takeCase row_5_4_2_1_1 (takeCase row_5_4_2_1_2 (capEnd (by decide))))

private lemma row_5_4_2_2_1 : certified 1771393619798187 1772958687085440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_2_2 : certified 77017113904269 73873278628560 [23, 47] := branch (takeCase row_5_4_2_2_1 (capEnd (by decide)))

private lemma row_5_4_2 : certified 213343805829 193893119760 [19, 23, 47] := branch (takeCase row_5_4_2_1 (takeCase row_5_4_2_2 (capEnd (by decide))))

private lemma row_5_4_3_1_1 : certified 1584931133503641 1582471012608000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_3_1 : certified 68910049282767 65936292192000 [23, 47] := branch (takeCase row_5_4_3_1_1 (capEnd (by decide)))

private lemma row_5_4_3 : certified 3626844699093 3296814609600 [19, 23, 47] := branch (takeCase row_5_4_3_1 (capEnd (by decide)))

private lemma row_5_4 : certified 738213861 631573680 [17, 19, 23, 47] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1_1_1 : certified 60326098507059 60025101373440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_5_1_1_2 : certified 1387500265662357 1383078377479680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_5_1_1 : certified 2622873848133 2501045890560 [23, 47] := branch (takeCase row_5_5_1_1_1 (takeCase row_5_5_1_1_2 (capEnd (by decide))))

private lemma row_5_5_1_2_1 : certified 1146195871634121 1143478181164032 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_5_1_2 : certified 49834603114527 47644924215168 [23, 47] := branch (takeCase row_5_5_1_2_1 (capEnd (by decide)))

private lemma row_5_5_1 : certified 138045992007 125052294528 [19, 23, 47] := branch (takeCase row_5_5_1_1 (takeCase row_5_5_1_2 (capEnd (by decide))))

private lemma row_5_5_2_1_1 : certified 1025543674620003 1023761451202560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_5_2_1 : certified 44588855418261 42656727133440 [23, 47] := branch (takeCase row_5_5_2_1_1 (capEnd (by decide)))

private lemma row_5_5_2 : certified 2346781864119 2132836356672 [19, 23, 47] := branch (takeCase row_5_5_2_1 (capEnd (by decide)))

private lemma row_5_5 : certified 8120352471 6947349696 [17, 19, 23, 47] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1_1_1 : certified 663587083577649 660276453934080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_6_1_1 : certified 28851612329463 27511518913920 [23, 47] := branch (takeCase row_5_6_1_1_1 (capEnd (by decide)))

private lemma row_5_6_1 : certified 1518505912077 1375575945696 [19, 23, 47] := branch (takeCase row_5_6_1_1 (capEnd (by decide)))

private lemma row_5_6 : certified 89323877181 76420885872 [17, 19, 23, 47] := branch (takeCase row_5_6_1 (capEnd (by decide)))

private lemma row_5_7_1_1_1 : certified 7299457919354139 7263041332101120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_7_1_1 : certified 317367735624093 302626722170880 [23, 47] := branch (takeCase row_5_7_1_1_1 (capEnd (by decide)))

private lemma row_5_7_1 : certified 16703565032847 15131336108544 [19, 23, 47] := branch (takeCase row_5_7_1_1 (capEnd (by decide)))

private lemma row_5_7 : certified 982562648991 840629783808 [17, 19, 23, 47] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5 : certified 50421 39216 [11, 17, 19, 23, 47] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (capEnd (by decide)))))))))

private lemma row_6_1_1_1_1 : certified 28842475893 28461611520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_6_1_1_1_2 : certified 663376945539 655802965440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_1_3 : certified 15257669747397 15084654105600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_1_4 : certified 350926404190131 346948230329280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_1_5 : certified 8071307296373013 7979810483473920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_1 : certified 1254020691 1185900480 [23, 47] := branch (takeCase row_6_1_1_1_1 (takeCase row_6_1_1_1_2 (takeCase row_6_1_1_1_3 (takeCase row_6_1_1_1_4 (takeCase row_6_1_1_1_5 (capEnd (by decide)))))))

private lemma row_6_1_1_2_1 : certified 548007041967 542193699456 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2_2 : certified 12604161965241 12493046491632 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2_3 : certified 289895725200543 287362660711680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_2_4 : certified 6667601679612489 6609363787772784 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_2 : certified 23826393129 22591404144 [23, 47] := branch (takeCase row_6_1_1_2_1 (takeCase row_6_1_1_2_2 (takeCase row_6_1_1_2_3 (takeCase row_6_1_1_2_4 (capEnd (by decide))))))

private lemma row_6_1_1_3_1 : certified 10412133797373 10303103370240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3_2 : certified 239479077339579 237400673489280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3_3 : certified 5508018778810317 5460644786227200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 452701469451 429295973760 [23, 47] := branch (takeCase row_6_1_1_3_1 (takeCase row_6_1_1_3_2 (takeCase row_6_1_1_3_3 (capEnd (by decide)))))

private lemma row_6_1_1_4_1 : certified 197830542150087 195760387115136 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_4_2 : certified 4550102469452001 4510645586444592 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_4 : certified 8601327919569 8156682796464 [23, 47] := branch (takeCase row_6_1_1_4_1 (takeCase row_6_1_1_4_2 (capEnd (by decide))))

private lemma row_6_1_1_5_1 : certified 3758780300851653 3719448778268160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_5 : certified 163425230471811 154977032427840 [23, 47] := branch (takeCase row_6_1_1_5_1 (capEnd (by decide)))

private lemma row_6_1_1 : certified 66001089 59295024 [19, 23, 47] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase row_6_1_1_4 (takeCase row_6_1_1_5 (capEnd (by decide)))))))

private lemma row_6_1_2_1_1 : certified 490322090181 485428596480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_2_1_2 : certified 11277408074163 11185083910560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_1_3 : certified 259380385705749 257277156134400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_1_4 : certified 5965748871232227 5917394817282720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_1 : certified 21318351747 20226191520 [23, 47] := branch (takeCase row_6_1_2_1_1 (takeCase row_6_1_2_1_2 (takeCase row_6_1_2_1_3 (takeCase row_6_1_2_1_4 (capEnd (by decide))))))

private lemma row_6_1_2_2_1 : certified 9316119713439 9247414762944 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2_2 : certified 214270753409097 213075848496168 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_2_3 : certified 4928227328409231 4901129824360320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 405048683193 385308948456 [23, 47] := branch (takeCase row_6_1_2_2_1 (takeCase row_6_1_2_2_2 (takeCase row_6_1_2_2_3 (capEnd (by decide)))))

private lemma row_6_1_2_3_1 : certified 177006274555341 175725151925760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_3_2 : certified 4071144314772843 4049000375622720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_3 : certified 7695924980667 7321881330240 [23, 47] := branch (takeCase row_6_1_2_3_1 (takeCase row_6_1_2_3_2 (capEnd (by decide))))

private lemma row_6_1_2_4_1 : certified 3363119216551479 3338802158019264 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_4 : certified 146222574632673 139116756584136 [23, 47] := branch (takeCase row_6_1_2_4_1 (capEnd (by decide)))

private lemma row_6_1_2 : certified 1122018513 1011309576 [19, 23, 47] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase row_6_1_2_3 (takeCase row_6_1_2_4 (capEnd (by decide))))))

private lemma row_6_1_3_1_1 : certified 8335475533077 8253867340800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_3_1_2 : certified 191715937260771 190182859977600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_1_3 : certified 4409466556997733 4374549690624000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_1 : certified 362411979699 343911139200 [23, 47] := branch (takeCase row_6_1_3_1_1 (takeCase row_6_1_3_1_2 (takeCase row_6_1_3_1_3 (capEnd (by decide)))))

private lemma row_6_1_3_2_1 : certified 158374035128463 157236172842240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_3_2_2 : certified 3642602807954649 3622983482573280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_2 : certified 6885827614281 6551507201760 [23, 47] := branch (takeCase row_6_1_3_2_1 (takeCase row_6_1_3_2_2 (capEnd (by decide))))

private lemma row_6_1_3_3_1 : certified 3009106667440797 2987899977369600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_3 : certified 130830724671339 124495832390400 [23, 47] := branch (takeCase row_6_1_3_3_1 (capEnd (by decide)))

private lemma row_6_1_3 : certified 19074314721 17195556960 [19, 23, 47] := branch (takeCase row_6_1_3_1 (takeCase row_6_1_3_2 (takeCase row_6_1_3_3 (capEnd (by decide)))))

private lemma row_6_1_4_1_1 : certified 141703084062309 140317325994240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_1_4_1_2 : certified 3259170933433107 3233145053117280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_4_1 : certified 6161003654883 5846555249760 [23, 47] := branch (takeCase row_6_1_4_1_1 (takeCase row_6_1_4_1_2 (capEnd (by decide))))

private lemma row_6_1_4_2_1 : certified 2692358597183871 2673045060190272 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_4_2 : certified 117059069442777 111376877507928 [23, 47] := branch (takeCase row_6_1_4_2_1 (capEnd (by decide)))

private lemma row_6_1_4 : certified 324263350257 292327762488 [19, 23, 47] := branch (takeCase row_6_1_4_1 (takeCase row_6_1_4_2 (capEnd (by decide))))

private lemma row_6_1_5_1_1 : certified 2408952429059253 2385396123102720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_5_1 : certified 104737062133011 99391505129280 [23, 47] := branch (takeCase row_6_1_5_1_1 (capEnd (by decide)))

private lemma row_6_1_5 : certified 5512476954369 4969575256464 [19, 23, 47] := branch (takeCase row_6_1_5_1 (capEnd (by decide)))

private lemma row_6_1 : certified 3882417 3294168 [17, 19, 23, 47] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1_1 : certified 317267234823 315449527680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_6_2_1_1_2 : certified 7297146400929 7268482866960 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_1_3 : certified 167834367221367 167188249670400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_1_4 : certified 3860190446091441 3845342886149520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 13794227601 13143730320 [23, 47] := branch (takeCase row_6_2_1_1_1 (takeCase row_6_2_1_1_2 (takeCase row_6_2_1_1_3 (takeCase row_6_2_1_1_4 (capEnd (by decide))))))

private lemma row_6_2_1_2_1 : certified 6028077461637 6009313502304 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2_2 : certified 138645781617651 138464598615588 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2_3 : certified 3188852977205973 3184936156221120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 262090324419 250388062596 [23, 47] := branch (takeCase row_6_2_1_2_1 (takeCase row_6_2_1_2_2 (takeCase row_6_2_1_2_3 (capEnd (by decide)))))

private lemma row_6_2_1_3_1 : certified 114533471771103 114192729020160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_3_2 : certified 2634269850735369 2631190797839520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_3 : certified 4979716163961 4758030375840 [23, 47] := branch (takeCase row_6_2_1_3_1 (takeCase row_6_2_1_3_2 (capEnd (by decide))))

private lemma row_6_2_1_4_1 : certified 2176135963650957 2169677623859424 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_4 : certified 94614607115259 90403234327476 [23, 47] := branch (takeCase row_6_2_1_4_1 (capEnd (by decide)))

private lemma row_6_2_1 : certified 726011979 657186516 [19, 23, 47] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase row_6_2_1_3 (takeCase row_6_2_1_4 (capEnd (by decide))))))

private lemma row_6_2_2_1_1 : certified 5393542991991 5380166944320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_2_1_2 : certified 124051488815793 123968013342040 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_2_1_3 : certified 2853184242763239 2851488480489600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_1 : certified 234501869217 224173622680 [23, 47] := branch (takeCase row_6_2_2_1_1 (takeCase row_6_2_2_1_2 (takeCase row_6_2_2_1_3 (capEnd (by decide)))))

private lemma row_6_2_2_2_1 : certified 102477316847829 102492180289296 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_2_2_2 : certified 2356978287500067 2361590654165862 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_2 : certified 4455535515123 4270507512054 [23, 47] := branch (takeCase row_6_2_2_2_1 (takeCase row_6_2_2_2_2 (capEnd (by decide))))

private lemma row_6_2_2_3_1 : certified 1947069020108751 1947620433843840 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_3 : certified 84655174787337 81150851410160 [23, 47] := branch (takeCase row_6_2_2_3_1 (capEnd (by decide)))

private lemma row_6_2_2 : certified 12342203643 11208681134 [19, 23, 47] := branch (takeCase row_6_2_2_1 (takeCase row_6_2_2_2 (takeCase row_6_2_2_3 (capEnd (by decide)))))

private lemma row_6_2_3_1_1 : certified 91690230863847 91480363027200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_3_1_2 : certified 2108875309868481 2107860031418400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_3_1 : certified 3986531776689 3811681792800 [23, 47] := branch (takeCase row_6_2_3_1_1 (takeCase row_6_2_3_1_2 (capEnd (by decide))))

private lemma row_6_2_3_2_1 : certified 1742114386413093 1742700915668160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_3_2 : certified 75744103757091 72612538152840 [23, 47] := branch (takeCase row_6_2_3_2_1 (capEnd (by decide)))

private lemma row_6_2_3 : certified 209817461931 190584089640 [19, 23, 47] := branch (takeCase row_6_2_3_1 (takeCase row_6_2_3_2 (capEnd (by decide))))

private lemma row_6_2_4_1_1 : certified 1558733924685399 1555183696436160 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_4_1 : certified 67771040203713 64799320684840 [23, 47] := branch (takeCase row_6_2_4_1_1 (capEnd (by decide)))

private lemma row_6_2_4 : certified 3566896852827 3239966034242 [19, 23, 47] := branch (takeCase row_6_2_4_1 (capEnd (by decide)))

private lemma row_6_2 : certified 42706587 36510362 [17, 19, 23, 47] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1_1 : certified 3489939583053 3472316605440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_6_3_1_1_2 : certified 80268610410219 80007961783680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_3_1_1_3 : certified 1846178039435037 1840327800883200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_1 : certified 151736503611 144679858560 [23, 47] := branch (takeCase row_6_3_1_1_1 (takeCase row_6_3_1_1_2 (takeCase row_6_3_1_1_3 (capEnd (by decide)))))

private lemma row_6_3_1_2_1 : certified 66308852078007 66147631333632 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_3_1_2_2 : certified 1525103597794161 1524151671979104 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_2 : certified 2882993568609 2756151305568 [23, 47] := branch (takeCase row_6_3_1_2_1 (takeCase row_6_3_1_2_2 (capEnd (by decide))))

private lemma row_6_3_1_3_1 : certified 1259868189482133 1256978611169280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_3 : certified 54776877803571 52374108798720 [23, 47] := branch (takeCase row_6_3_1_3_1 (capEnd (by decide)))

private lemma row_6_3_1 : certified 7986131769 7233992928 [19, 23, 47] := branch (takeCase row_6_3_1_1 (takeCase row_6_3_1_2 (takeCase row_6_3_1_3 (capEnd (by decide)))))

private lemma row_6_3_2_1_1 : certified 59328972911901 59222288770560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_3_2_1_2 : certified 1364566376973723 1364580237088320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_2_1 : certified 2579520561387 2467595365440 [23, 47] := branch (takeCase row_6_3_2_1_1 (takeCase row_6_3_2_1_2 (capEnd (by decide))))

private lemma row_6_3_2_2_1 : certified 1127250485326119 1128184601079168 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_2_2 : certified 49010890666353 47007691711632 [23, 47] := branch (takeCase row_6_3_2_2_1 (capEnd (by decide)))

private lemma row_6_3_2 : certified 135764240073 123379768272 [19, 23, 47] := branch (takeCase row_6_3_2_1 (takeCase row_6_3_2_2 (capEnd (by decide))))

private lemma row_6_3_3_1_1 : certified 1008592539502317 1006971815577600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_3_1 : certified 43851849543579 41957158982400 [23, 47] := branch (takeCase row_6_3_3_1_1 (capEnd (by decide)))

private lemma row_6_3_3 : certified 2307992081241 2097857949120 [19, 23, 47] := branch (takeCase row_6_3_3_1 (capEnd (by decide)))

private lemma row_6_3 : certified 469772457 401888496 [17, 19, 23, 47] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1_1_1 : certified 38389335413583 38197854460800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_4_1_1_2 : certified 882954714512409 880142229867600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_1_1 : certified 1669101539721 1591577269200 [23, 47] := branch (takeCase row_6_4_1_1_1 (takeCase row_6_4_1_1_2 (capEnd (by decide))))

private lemma row_6_4_1_2_1 : certified 729397372858077 727669127478240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_1_2 : certified 31712929254699 30319546978260 [23, 47] := branch (takeCase row_6_4_1_2_1 (capEnd (by decide)))

private lemma row_6_4_1 : certified 87847449459 79578863460 [19, 23, 47] := branch (takeCase row_6_4_1_1 (takeCase row_6_4_1_2 (capEnd (by decide))))

private lemma row_6_4_2_1_1 : certified 652618702030911 651485628859200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_2_1 : certified 28374726175257 27145234535800 [23, 47] := branch (takeCase row_6_4_2_1_1 (capEnd (by decide)))

private lemma row_6_4_2 : certified 1493406640803 1357261726790 [19, 23, 47] := branch (takeCase row_6_4_2_1 (capEnd (by decide)))

private lemma row_6_4 : certified 5167497027 4421047970 [17, 19, 23, 47] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (capEnd (by decide))))

private lemma row_6_5_1_1_1 : certified 422282689549413 420178770869760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_5_1_1 : certified 18360116936931 17507448786240 [23, 47] := branch (takeCase row_6_5_1_1_1 (capEnd (by decide)))

private lemma row_6_5_1_2_1 : certified 8023371101438847 8004405585068928 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_5_1_2 : certified 348842221801689 333516899377872 [23, 47] := branch (takeCase row_6_5_1_2_1 (capEnd (by decide)))

private lemma row_6_5_1 : certified 966321944049 875372439312 [19, 23, 47] := branch (takeCase row_6_5_1_1 (takeCase row_6_5_1_2 (capEnd (by decide))))

private lemma row_6_5_2_1_1 : certified 7178805722340021 7166382369834240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_5_2_1 : certified 312121987927827 298599265409760 [23, 47] := branch (takeCase row_6_5_2_1_1 (capEnd (by decide)))

private lemma row_6_5_2 : certified 16427473048833 14929963270488 [19, 23, 47] := branch (takeCase row_6_5_2_1 (capEnd (by decide)))

private lemma row_6_5 : certified 56842467297 48631802184 [17, 19, 23, 47] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1_1_1 : certified 4645109585043543 4621968851368320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_6_1_1 : certified 201961286306241 192582035473680 [23, 47] := branch (takeCase row_6_6_1_1_1 (capEnd (by decide)))

private lemma row_6_6_1 : certified 10629541384539 9629101773684 [19, 23, 47] := branch (takeCase row_6_6_1_1 (capEnd (by decide)))

private lemma row_6_6 : certified 625267140267 534950098538 [17, 19, 23, 47] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6 : certified 352947 274514 [11, 17, 19, 23, 47] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (capEnd (by decide))))))))

private lemma row_7_1_1_1_1 : certified 201897331251 199231488000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_7_1_1_1_2 : certified 4643638618773 4590625536000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_1_3 : certified 106803688231779 105592688640000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_1_4 : certified 2456484829330917 2428640140032000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_1 : certified 8778144837 8301312000 [23, 47] := branch (takeCase row_7_1_1_1_1 (takeCase row_7_1_1_1_2 (takeCase row_7_1_1_1_3 (takeCase row_7_1_1_1_4 (capEnd (by decide))))))

private lemma row_7_1_1_2_1 : certified 3836049293769 3795359846400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_7_1_1_2_2 : certified 88229133756687 87451416460800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2_3 : certified 2029270076403801 2011540718592000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_2 : certified 166784751903 158139993600 [23, 47] := branch (takeCase row_7_1_1_2_1 (takeCase row_7_1_1_2_2 (takeCase row_7_1_1_2_3 (capEnd (by decide)))))

private lemma row_7_1_1_3_1 : certified 72884936581611 72121798656000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_3_2 : certified 1676353541377053 1661806444032000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_3 : certified 3168910286157 3005074944000 [23, 47] := branch (takeCase row_7_1_1_3_1 (takeCase row_7_1_1_3_2 (capEnd (by decide))))

private lemma row_7_1_1_4_1 : certified 1384813795050609 1370324136038400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_4 : certified 60209295436983 57096839001600 [23, 47] := branch (takeCase row_7_1_1_4_1 (capEnd (by decide)))

private lemma row_7_1_1 : certified 462007623 415065600 [19, 23, 47] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase row_7_1_1_3 (takeCase row_7_1_1_4 (capEnd (by decide))))))

private lemma row_7_1_2_1_1 : certified 3432254631267 3398003712000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_7_1_2_1_2 : certified 78941856519141 78295668864000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_1_2_1_3 : certified 1815662699940243 1800941967360000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_1 : certified 149228462229 141583488000 [23, 47] := branch (takeCase row_7_1_2_1_1 (takeCase row_7_1_2_1_2 (takeCase row_7_1_2_1_3 (capEnd (by decide)))))

private lemma row_7_1_2_2_1 : certified 65212837994073 64731970713600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_1_2_2_2 : certified 1499895273863679 1491532491859200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_2 : certified 2835340782351 2697165446400 [23, 47] := branch (takeCase row_7_1_2_2_1 (takeCase row_7_1_2_2_2 (capEnd (by decide))))

private lemma row_7_1_2_3_1 : certified 1239043921887387 1230077343744000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_3 : certified 53871474864669 51253222656000 [23, 47] := branch (takeCase row_7_1_2_3_1 (capEnd (by decide)))

private lemma row_7_1_2 : certified 7854129591 7079174400 [19, 23, 47] := branch (takeCase row_7_1_2_1 (takeCase row_7_1_2_2 (takeCase row_7_1_2_3 (capEnd (by decide)))))

private lemma row_7_1_3_1_1 : certified 58348328731539 57777131520000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_1_3_1_2 : certified 1342011560825397 1331281405440000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_3_1 : certified 2536883857893 2407380480000 [23, 47] := branch (takeCase row_7_1_3_1_1 (takeCase row_7_1_3_1_2 (capEnd (by decide))))

private lemma row_7_1_3_2_1 : certified 1108618245899241 1100654355456000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_3_2 : certified 48200793299967 45860598144000 [23, 47] := branch (takeCase row_7_1_3_2_1 (capEnd (by decide)))

private lemma row_7_1_3 : certified 133520203047 120369024000 [19, 23, 47] := branch (takeCase row_7_1_3_1 (takeCase row_7_1_3_2 (capEnd (by decide))))

private lemma row_7_1_4_1_1 : certified 991921588436163 982222304256000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_1_4_1 : certified 43127025584181 40925929344000 [23, 47] := branch (takeCase row_7_1_4_1_1 (capEnd (by decide)))

private lemma row_7_1_4 : certified 2269843451799 2046296467200 [19, 23, 47] := branch (takeCase row_7_1_4_1 (capEnd (by decide)))

private lemma row_7_1 : certified 27176919 23059200 [17, 19, 23, 47] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1_1 : certified 2220870643761 2208148992000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_7_2_1_1_2 : certified 51080024806503 50879433024000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_2_1_1_3 : certified 1174840570549569 1170318965760000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_1 : certified 96559593207 92006208000 [23, 47] := branch (takeCase row_7_2_1_1_1 (takeCase row_7_2_1_1_2 (takeCase row_7_2_1_1_3 (capEnd (by decide)))))

private lemma row_7_2_1_2_1 : certified 42196542231459 42065238297600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_2_1_2_2 : certified 970520471323557 969253199107200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_2 : certified 1834632270933 1752718262400 [23, 47] := branch (takeCase row_7_2_1_2_1 (takeCase row_7_2_1_2_2 (capEnd (by decide))))

private lemma row_7_2_1_3_1 : certified 801734302397721 799349935104000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_3 : certified 34858013147727 33306247296000 [23, 47] := branch (takeCase row_7_2_1_3_1 (capEnd (by decide)))

private lemma row_7_2_1 : certified 5082083853 4600310400 [19, 23, 47] := branch (takeCase row_7_2_1_1 (takeCase row_7_2_1_2 (takeCase row_7_2_1_3 (capEnd (by decide)))))

private lemma row_7_2_2_1_1 : certified 37754800943937 37661207808000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_2_2_1_2 : certified 868360421710551 867776996576000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2_1 : certified 1641513084519 1569216992000 [23, 47] := branch (takeCase row_7_2_2_1_1 (takeCase row_7_2_2_1_2 (capEnd (by decide))))

private lemma row_7_2_2_2_1 : certified 717341217934803 717446008742400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2_2 : certified 31188748605861 29893583697600 [23, 47] := branch (takeCase row_7_2_2_2_1 (capEnd (by decide)))

private lemma row_7_2_2 : certified 86395425501 78460849600 [19, 23, 47] := branch (takeCase row_7_2_2_1 (takeCase row_7_2_2_2 (capEnd (by decide))))

private lemma row_7_2_3_1_1 : certified 641831616046929 640363207680000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_3_1 : certified 27905722436823 26681800320000 [23, 47] := branch (takeCase row_7_2_3_1_1 (capEnd (by decide)))

private lemma row_7_2_3 : certified 1468722233517 1334090016000 [19, 23, 47] := branch (takeCase row_7_2_3_1 (capEnd (by decide)))

private lemma row_7_2 : certified 298946109 255572800 [17, 19, 23, 47] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (capEnd (by decide)))))

private lemma row_7_3_1_1_1 : certified 24429577081371 24306241536000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_3_1_1_2 : certified 561880272871533 560056315392000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1_1 : certified 1062155525277 1012760064000 [23, 47] := branch (takeCase row_7_3_1_1_1 (takeCase row_7_3_1_1_2 (capEnd (by decide))))

private lemma row_7_3_1_2_1 : certified 464161964546049 463033901260800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1_2 : certified 20180954980263 19293079219200 [23, 47] := branch (takeCase row_7_3_1_2_1 (capEnd (by decide)))

private lemma row_7_3_1_3_1 : certified 8819077326374931 8798859436032000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1_3 : certified 383438144624997 366619143168000 [23, 47] := branch (takeCase row_7_3_1_3_1 (capEnd (by decide)))

private lemma row_7_3_1 : certified 55902922383 50638003200 [19, 23, 47] := branch (takeCase row_7_3_1_1 (takeCase row_7_3_1_2 (takeCase row_7_3_1_3 (capEnd (by decide)))))

private lemma row_7_3_2_1_1 : certified 415302810383307 414556452864000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_2_1 : certified 18056643929709 17273185536000 [23, 47] := branch (takeCase row_7_3_2_1_1 (capEnd (by decide)))

private lemma row_7_3_2_2_1 : certified 7890753397282833 7897300427059200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_2_2 : certified 343076234664471 329054184460800 [23, 47] := branch (takeCase row_7_3_2_2_1 (capEnd (by decide)))

private lemma row_7_3_2 : certified 950349680511 863659276800 [19, 23, 47] := branch (takeCase row_7_3_2_1 (takeCase row_7_3_2_2 (capEnd (by decide))))

private lemma row_7_3_3_1_1 : certified 7060147776516219 7048810045440000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_3_1 : certified 306962946805053 293700418560000 [23, 47] := branch (takeCase row_7_3_3_1_1 (capEnd (by decide)))

private lemma row_7_3_3 : certified 16155944568687 14685020928000 [19, 23, 47] := branch (takeCase row_7_3_3_1 (capEnd (by decide)))

private lemma row_7_3 : certified 3288407199 2813222400 [17, 19, 23, 47] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1_1_1 : certified 268725347895081 267385259520000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_4_1_1_2 : certified 6180683001586863 6161002021440000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_4_1_1 : certified 11683710778047 11141052480000 [23, 47] := branch (takeCase row_7_4_1_1_1 (takeCase row_7_4_1_1_2 (capEnd (by decide))))

private lemma row_7_4_1_2_1 : certified 5105781610006539 5093689193856000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_4_1_2 : certified 221990504782893 212237049744000 [23, 47] := branch (takeCase row_7_4_1_2_1 (capEnd (by decide)))

private lemma row_7_4_1 : certified 614932146213 557052624000 [19, 23, 47] := branch (takeCase row_7_4_1_1 (takeCase row_7_4_1_2 (capEnd (by decide))))

private lemma row_7_4_2_1_1 : certified 4568330914216377 4560404148480000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_4_2_1 : certified 198623083226799 190016839520000 [23, 47] := branch (takeCase row_7_4_2_1_1 (capEnd (by decide)))

private lemma row_7_4_2 : certified 10453846485621 9500841976000 [19, 23, 47] := branch (takeCase row_7_4_2_1 (capEnd (by decide)))

private lemma row_7_4 : certified 36172479189 30947368000 [17, 19, 23, 47] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1_1_1 : certified 2955978826845891 2941254457344000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_5_1_1 : certified 128520818558517 122552269056000 [23, 47] := branch (takeCase row_7_5_1_1_1 (capEnd (by decide)))

private lemma row_7_5_1 : certified 6764253608343 6127613452800 [19, 23, 47] := branch (takeCase row_7_5_1_1 (capEnd (by decide)))

private lemma row_7_5 : certified 397897271079 340422969600 [17, 19, 23, 47] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7 : certified 2470629 1921600 [11, 17, 19, 23, 47] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (capEnd (by decide)))))))

private lemma row_8_1_1_1_1 : certified 1413281318757 1394620623360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_8_1_1_1_2 : certified 32505470331411 32134383529920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_8_1_1_1_3 : certified 747625817622453 739148930380800 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_1 : certified 61447013859 58109192640 [23, 47] := branch (takeCase row_8_1_1_1_1 (takeCase row_8_1_1_1_2 (takeCase row_8_1_1_1_3 (capEnd (by decide)))))

private lemma row_8_1_1_2_1 : certified 26852345056383 26567522875008 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_8_1_1_2_2 : certified 617603936296809 612160006244976 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_2 : certified 1167493263321 1106980119792 [23, 47] := branch (takeCase row_8_1_1_2_1 (takeCase row_8_1_1_2_2 (capEnd (by decide))))

private lemma row_8_1_1_3_1 : certified 510194556071277 504852665656320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_3 : certified 22182372003099 21035527735680 [23, 47] := branch (takeCase row_8_1_1_3_1 (capEnd (by decide)))

private lemma row_8_1_1 : certified 3234053361 2905459632 [19, 23, 47] := branch (takeCase row_8_1_1_1 (takeCase row_8_1_1_2 (takeCase row_8_1_1_3 (capEnd (by decide)))))

private lemma row_8_1_2_1_1 : certified 24025782418869 23786029520640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_8_1_2_1_2 : certified 552592995633987 548069763538080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2_1 : certified 1044599235603 991084563360 [23, 47] := branch (takeCase row_8_1_2_1_1 (takeCase row_8_1_2_1_2 (capEnd (by decide))))

private lemma row_8_1_2_2_1 : certified 456489865958511 453123862368192 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2_2 : certified 19847385476457 18880160932008 [23, 47] := branch (takeCase row_8_1_2_2_1 (capEnd (by decide)))

private lemma row_8_1_2_3_1 : certified 8673307453211709 8610542686471680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2_3 : certified 377100324052683 358772611936320 [23, 47] := branch (takeCase row_8_1_2_3_1 (capEnd (by decide)))

private lemma row_8_1_2 : certified 54978907137 49554228168 [19, 23, 47] := branch (takeCase row_8_1_2_1 (takeCase row_8_1_2_2 (takeCase row_8_1_2_3 (capEnd (by decide)))))

private lemma row_8_1_3_1_1 : certified 408438301120773 404439980774400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_3_1 : certified 17758187005251 16851665865600 [23, 47] := branch (takeCase row_8_1_3_1_1 (capEnd (by decide)))

private lemma row_8_1_3_2_1 : certified 7760327721294687 7704581633752320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_3_2 : certified 337405553099769 321024234739680 [23, 47] := branch (takeCase row_8_1_3_2_1 (capEnd (by decide)))

private lemma row_8_1_3 : certified 934641421329 842583293280 [19, 23, 47] := branch (takeCase row_8_1_3_1 (takeCase row_8_1_3_2 (capEnd (by decide))))

private lemma row_8_1_4_1_1 : certified 6943451119053141 6875557152088320 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_1_4_1 : certified 301889179089267 286481548003680 [23, 47] := branch (takeCase row_8_1_4_1_1 (capEnd (by decide)))

private lemma row_8_1_4 : certified 15888904162593 14324077400184 [19, 23, 47] := branch (takeCase row_8_1_4_1 (capEnd (by decide)))

private lemma row_8_1 : certified 190238433 161414424 [17, 19, 23, 47] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1_1 : certified 15546094506327 15457045242240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_8_2_1_1_2 : certified 357560173645521 356156084123280 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_1_3 : certified 8223883993846983 8192233978387200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_1 : certified 675917152449 644043551760 [23, 47] := branch (takeCase row_8_2_1_1_1 (takeCase row_8_2_1_1_2 (takeCase row_8_2_1_1_3 (capEnd (by decide)))))

private lemma row_8_2_1_2_1 : certified 295375795620213 294456711864672 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_2_2 : certified 6793643299264899 6784773402548484 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_2 : certified 12842425896531 12269029661028 [23, 47] := branch (takeCase row_8_2_1_2_1 (takeCase row_8_2_1_2_2 (capEnd (by decide))))

private lemma row_8_2_1_3_1 : certified 5612140116784047 5595450377690880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_3 : certified 244006092034089 233143765737120 [23, 47] := branch (takeCase row_8_2_1_3_1 (capEnd (by decide)))

private lemma row_8_2_1 : certified 35574586971 32202177588 [19, 23, 47] := branch (takeCase row_8_2_1_1 (takeCase row_8_2_1_2 (takeCase row_8_2_1_3 (capEnd (by decide)))))

private lemma row_8_2_2_1_1 : certified 264283606607559 263628493853760 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_2_1_2 : certified 6078522951973857 6074439879213720 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_2_1 : certified 11490591591633 10984520577240 [23, 47] := branch (takeCase row_8_2_2_1_1 (takeCase row_8_2_2_1_2 (capEnd (by decide))))

private lemma row_8_2_2_2_1 : certified 5021388525543621 5022122807914128 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_2_2 : certified 218321240241027 209255116996422 [23, 47] := branch (takeCase row_8_2_2_2_1 (capEnd (by decide)))

private lemma row_8_2_2 : certified 604767978507 549226028862 [19, 23, 47] := branch (takeCase row_8_2_2_1 (takeCase row_8_2_2_2 (capEnd (by decide))))

private lemma row_8_2_3_1_1 : certified 4492821312328503 4482543120249600 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_3_1 : certified 195340057057761 186772630010400 [23, 47] := branch (takeCase row_8_2_3_1_1 (capEnd (by decide)))

private lemma row_8_2_3 : certified 10281055634619 9338631500520 [19, 23, 47] := branch (takeCase row_8_2_3_1 (capEnd (by decide)))

private lemma row_8_2 : certified 2092622763 1789009866 [17, 19, 23, 47] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1_1_1 : certified 171007039569597 170143716049920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_8_3_1_1_2 : certified 3933161910100731 3920394790650240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_3_1_1 : certified 7435088676939 7089321502080 [23, 47] := branch (takeCase row_8_3_1_1_1 (takeCase row_8_3_1_1_2 (capEnd (by decide))))

private lemma row_8_3_1_2_1 : certified 3249133751822343 3241237790750976 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_3_1_2 : certified 141266684861841 135051574614624 [23, 47] := branch (takeCase row_8_3_1_2_1 (capEnd (by decide)))

private lemma row_8_3_1 : certified 391320456681 354466075104 [19, 23, 47] := branch (takeCase row_8_3_1_1 (takeCase row_8_3_1_2 (capEnd (by decide))))

private lemma row_8_3_2_1_1 : certified 2907119672683149 2901895601518080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_3_2_1 : certified 126396507507963 120912316729920 [23, 47] := branch (takeCase row_8_3_2_1_1 (capEnd (by decide)))

private lemma row_8_3_2 : certified 6652447763577 6045615836496 [19, 23, 47] := branch (takeCase row_8_3_2_1 (capEnd (by decide)))

private lemma row_8_3 : certified 23018850393 19692559728 [17, 19, 23, 47] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1_1_1 : certified 1881077435265567 1871697094934400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_4_1_1 : certified 81785975446329 77987378955600 [23, 47] := branch (takeCase row_8_4_1_1_1 (capEnd (by decide)))

private lemma row_8_4_1 : certified 4304525023491 3899368947780 [19, 23, 47] := branch (takeCase row_8_4_1_1 (capEnd (by decide)))

private lemma row_8_4 : certified 253207354323 216631608210 [17, 19, 23, 47] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8 : certified 17294403 13451202 [11, 17, 19, 23, 47] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (capEnd (by decide))))))

private lemma row_9_1_1_1_1 : certified 9892969231299 9762344570880 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_9_1_1_1_2 : certified 227538292319877 224940689487360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_1_3 : certified 5233380723357171 5174042622566400 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_1 : certified 430129097013 406764357120 [23, 47] := branch (takeCase row_9_1_1_1_1 (takeCase row_9_1_1_1_2 (takeCase row_9_1_1_1_3 (capEnd (by decide)))))

private lemma row_9_1_1_2_1 : certified 187966415394681 185972664075264 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_9_1_1_2_2 : certified 4323227554077663 4285120134734208 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_2 : certified 8172452843247 7748861003136 [23, 47] := branch (takeCase row_9_1_1_2_1 (takeCase row_9_1_1_2_2 (capEnd (by decide))))

private lemma row_9_1_1_3_1 : certified 3571361892498939 3533968734658560 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_3 : certified 155276604021693 147248697277440 [23, 47] := branch (takeCase row_9_1_1_3_1 (capEnd (by decide)))

private lemma row_9_1_1 : certified 22638373527 20338217856 [19, 23, 47] := branch (takeCase row_9_1_1_1 (takeCase row_9_1_1_2 (takeCase row_9_1_1_3 (capEnd (by decide)))))

private lemma row_9_1_2_1_1 : certified 168180476932083 166502210181120 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_9_1_2_1_2 : certified 3868150969437909 3836488426256640 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_1_2_1 : certified 7312194649221 6937592090880 [23, 47] := branch (takeCase row_9_1_2_1_1 (takeCase row_9_1_2_1_2 (capEnd (by decide))))

private lemma row_9_1_2_2_1 : certified 3195429061709577 3171867103950336 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_1_2_2 : certified 138931698335199 132161129331264 [23, 47] := branch (takeCase row_9_1_2_2_1 (capEnd (by decide)))

private lemma row_9_1_2 : certified 384852349959 346879604544 [19, 23, 47] := branch (takeCase row_9_1_2_1 (takeCase row_9_1_2_2 (capEnd (by decide))))

private lemma row_9_1_3_1_1 : certified 2859068107845411 2831079925555200 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_1_3_1 : certified 124307309036757 117961663564800 [23, 47] := branch (takeCase row_9_1_3_1_1 (capEnd (by decide)))

private lemma row_9_1_3 : certified 6542489949303 5898083178240 [19, 23, 47] := branch (takeCase row_9_1_3_1 (capEnd (by decide)))

private lemma row_9_1 : certified 1331669031 1129900992 [17, 19, 23, 47] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1_1_1 : certified 108822661544289 108199318993920 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_9_2_1_1_2 : certified 2502921215518647 2493092641818240 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_2_1_1 : certified 4731420067143 4508304958080 [23, 47] := branch (takeCase row_9_2_1_1_1 (takeCase row_9_2_1_1_2 (capEnd (by decide))))

private lemma row_9_2_1_2_1 : certified 2067630569341491 2061197026834176 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_2_1_2 : certified 89896981275717 85883209451424 [23, 47] := branch (takeCase row_9_2_1_2_1 (capEnd (by decide)))

private lemma row_9_2_1 : certified 249022108797 225415247904 [19, 23, 47] := branch (takeCase row_9_2_1_1 (takeCase row_9_2_1_2 (capEnd (by decide))))

private lemma row_9_2_2_1_1 : certified 1849985246252913 1845399496174080 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_2_2_1 : certified 80434141141431 76891645673920 [23, 47] := branch (takeCase row_9_2_2_1_1 (capEnd (by decide)))

private lemma row_9_2_2 : certified 4233375849549 3844582283696 [19, 23, 47] := branch (takeCase row_9_2_2_1 (capEnd (by decide)))

private lemma row_9_2 : certified 14648359341 12523069328 [17, 19, 23, 47] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1_1_1 : certified 1197049276987179 1191006037647360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_3_1_1 : certified 52045620738573 49625251568640 [23, 47] := branch (takeCase row_9_3_1_1_1 (capEnd (by decide)))

private lemma row_9_3_1 : certified 2739243196767 2481262578432 [19, 23, 47] := branch (takeCase row_9_3_1_1 (capEnd (by decide)))

private lemma row_9_3 : certified 161131952751 137847921024 [17, 19, 23, 47] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9 : certified 121060821 94158416 [11, 17, 19, 23, 47] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (capEnd (by decide)))))

private lemma row_10_1_1_1_1 : certified 69250784619093 68336412203520 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_10_1_1_1_2 : certified 1592768046239139 1574584831189440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_10_1_1_1 : certified 3010903679091 2847350508480 [23, 47] := branch (takeCase row_10_1_1_1_1 (takeCase row_10_1_1_1_2 (capEnd (by decide))))

private lemma row_10_1_1_2_1 : certified 1315764907762767 1301808652477056 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_10_1_1_2 : certified 57207169902729 54242027186544 [23, 47] := branch (takeCase row_10_1_1_2_1 (capEnd (by decide)))

private lemma row_10_1_1 : certified 158468614689 142367525424 [19, 23, 47] := branch (takeCase row_10_1_1_1 (takeCase row_10_1_1_2 (capEnd (by decide))))

private lemma row_10_1_2_1_1 : certified 1177263338524581 1165515474804480 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_10_1_2_1 : certified 51185362544547 48563144783520 [23, 47] := branch (takeCase row_10_1_2_1_1 (capEnd (by decide)))

private lemma row_10_1_2 : certified 2693966449713 2428157239176 [19, 23, 47] := branch (takeCase row_10_1_2_1 (capEnd (by decide)))

private lemma row_10_1 : certified 9321683217 7909306968 [17, 19, 23, 47] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1_1_1 : certified 761758630810023 757395235255680 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_10_2_1_1 : certified 33119940470001 31558134802320 [23, 47] := branch (takeCase row_10_2_1_1_1 (capEnd (by decide)))

private lemma row_10_2_1 : certified 1743154761579 1577906740116 [19, 23, 47] := branch (takeCase row_10_2_1_1 (capEnd (by decide)))

private lemma row_10_2 : certified 102538515387 87661485562 [17, 19, 23, 47] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3_1_1_1 : certified 8379344938910253 8337042288829440 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_10_3_1_1 : certified 364319345170011 347376762034560 [23, 47] := branch (takeCase row_10_3_1_1_1 (capEnd (by decide)))

private lemma row_10_3_1 : certified 19174702377369 17368838101728 [19, 23, 47] := branch (takeCase row_10_3_1_1 (capEnd (by decide)))

private lemma row_10_3 : certified 1127923669257 964935450096 [17, 19, 23, 47] := branch (takeCase row_10_3_1 (capEnd (by decide)))

private lemma row_10 : certified 847425747 659108914 [11, 17, 19, 23, 47] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1_1_1 : certified 484755492333651 478354885632000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_11_1_1_1 : certified 21076325753637 19931453568000 [23, 47] := branch (takeCase row_11_1_1_1_1 (capEnd (by decide)))

private lemma row_11_1_1 : certified 1109280302823 996572678400 [19, 23, 47] := branch (takeCase row_11_1_1_1 (capEnd (by decide)))

private lemma row_11_1_2_1_1 : certified 8240843369672067 8158608327168000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_11_1_2_1 : certified 358297537811829 339942013632000 [23, 47] := branch (takeCase row_11_1_2_1_1 (capEnd (by decide)))

private lemma row_11_1_2 : certified 18857765147991 16997100681600 [19, 23, 47] := branch (takeCase row_11_1_2_1 (capEnd (by decide)))

private lemma row_11_1 : certified 65251782519 55365148800 [17, 19, 23, 47] := branch (takeCase row_11_1_1 (takeCase row_11_1_2 (capEnd (by decide))))

private lemma row_11_2_1_1_1 : certified 5332310415670161 5301766649088000 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_11_2_1_1 : certified 231839583290007 220906943712000 [23, 47] := branch (takeCase row_11_2_1_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 12202083331053 11045347185600 [19, 23, 47] := branch (takeCase row_11_2_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 717769607709 613630399200 [17, 19, 23, 47] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11 : certified 5931980229 4613762400 [11, 17, 19, 23, 47] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1_1_1_1 : certified 3393288446335557 3348484199631360 [47] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_12_1_1_1 : certified 147534280275459 139520174984640 [23, 47] := branch (takeCase row_12_1_1_1_1 (capEnd (by decide)))

private lemma row_12_1_1 : certified 7764962119761 6976008749232 [19, 23, 47] := branch (takeCase row_12_1_1_1 (capEnd (by decide)))

private lemma row_12_1 : certified 456762477633 387556041624 [17, 19, 23, 47] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12 : certified 41523861603 32296336802 [11, 17, 19, 23, 47] := branch (takeCase row_12_1 (capEnd (by decide)))

private lemma row : certified 3 2 [7, 11, 17, 19, 23, 47] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (capEnd (by decide))))))))))))))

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
    (rel : B*M = A*3) (cop : A.Coprime 3)
    (mx : bounded (W*p) M) (smallM : M < W*W) (dp : p ∣ M) (pp : 0 < p) (pw : p ≤ W) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (cap : 2*B+3*L ≤ 3*S)
    (small : ∀ E : ℕ, 0 < E → 2 ∣ E → E < L → 2*A*3+E = sig (A*3) → hits b E)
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
  have he : 2*A*3+E = sig (A*3) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 3 = 4 by decide] at val
  have defA := sig_def np (by decide : 1 < 3) (show A*3 ∣ B*M by rw [rel]) defi
  have h6 : 2 ∣ E := by omega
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

private def start : Finset ℕ := {1,3,7,11,17,19}
private lemma initial : band start 17 := by
  intro i lo hi
  change i+17 ≤ 58 at hi
  have u : i ≤ 41 := by omega
  interval_cases i
  · exact ⟨{17},by decide,by decide⟩
  · exact ⟨{1,17},by decide,by decide⟩
  · exact ⟨{19},by decide,by decide⟩
  · exact ⟨{1,19},by decide,by decide⟩
  · exact ⟨{1,3,17},by decide,by decide⟩
  · exact ⟨{3,19},by decide,by decide⟩
  · exact ⟨{1,3,19},by decide,by decide⟩
  · exact ⟨{7,17},by decide,by decide⟩
  · exact ⟨{1,7,17},by decide,by decide⟩
  · exact ⟨{7,19},by decide,by decide⟩
  · exact ⟨{1,7,19},by decide,by decide⟩
  · exact ⟨{11,17},by decide,by decide⟩
  · exact ⟨{1,11,17},by decide,by decide⟩
  · exact ⟨{11,19},by decide,by decide⟩
  · exact ⟨{1,11,19},by decide,by decide⟩
  · exact ⟨{1,3,11,17},by decide,by decide⟩
  · exact ⟨{3,11,19},by decide,by decide⟩
  · exact ⟨{1,3,11,19},by decide,by decide⟩
  · exact ⟨{7,11,17},by decide,by decide⟩
  · exact ⟨{17,19},by decide,by decide⟩
  · exact ⟨{1,17,19},by decide,by decide⟩
  · exact ⟨{1,7,11,19},by decide,by decide⟩
  · exact ⟨{3,17,19},by decide,by decide⟩
  · exact ⟨{1,3,17,19},by decide,by decide⟩
  · exact ⟨{1,3,7,11,19},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 7, 11, 17, 19, 21, 23, 33, 47, 51, 57, 69, 77, 119, 133, 141, 161, 187, 209, 231, 253, 323, 329, 357, 391, 399, 437, 483, 517, 561, 627, 759, 799, 893, 969, 987, 1081, 1173, 1309, 1311, 1463, 1551, 1771, 2261, 2397, 2679, 2737, 3059, 3243, 3553, 3619, 3927, 4301, 4389, 4807, 5313, 5593, 6251, 6783, 7429, 7567, 8211, 8789, 9177, 9823, 10659, 10857, 11891, 12903, 14421, 15181, 16779, 18377, 18753, 20539, 22287, 22701, 24871, 26367, 29469, 30107, 33649, 35673, 45543, 52003, 55131, 61523, 61617, 68761, 74613, 81719, 83237, 90321, 100947, 106267, 128639, 143773, 156009, 166991, 184569, 202147, 206283, 225929, 245157, 249711, 318801, 349163, 385917, 431319, 500973, 572033, 606441, 677787, 1047489, 1168937, 1415029, 1581503, 1716099, 2444141, 3506811, 3840793, 4245087, 4744509, 7332423, 11522379, 26885551]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 80656653 19 17 78595827 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (lo : E < 17)
    (he : 2*A*3+E = sig (A*3)) (ho : Odd A) (mult : 4 ∣ sig (A*3))
    (ne : sig (A*3) ≠ 2*(A*3)+6) (tiny : sig (A*3) ≠ 2*(A*3)+2) : E=10 ∨ E=14 := by
  obtain ⟨v,hv⟩ := ho
  omega

set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q)
    (c d e f g h a b : ℕ) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 3*7^c*11^d*17^e*19^f*23^g*47^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 3*7^c*11^d*17^e*19^f*23^g*47^h
  let D := 2*geomSum 7 c*geomSum 11 d*geomSum 17 e*geomSum 19 f*geomSum 23 g*geomSum 47 h
  let m := p^a*q^b
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 80656653 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow hc.ne' 7)) (Nat.le_self_pow hd.ne' 11))
      (Nat.le_self_pow he.ne' 17)) (Nat.le_self_pow hf.ne' 19)) (Nat.le_self_pow hg.ne' 23)) (Nat.le_self_pow hh.ne' 47))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 49^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 49^8 ≤ m := by
      rw [show 49^8=49^7*49 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 80656653*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=3) (by decide) (by decide)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=11) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=17) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sv : sig (1*N) = 2*D := by
    have base : sig 3 = 4 := by decide
    rw [show 1*N = 3*7^c*11^d*17^e*19^f*23^g*47^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*19^f*23^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*19^f) (23^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e) (19^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d) (17^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c) (11^d) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3) (7^c) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 7),
      sigSum (by norm_num : Nat.Prime 11),
      sigSum (by norm_num : Nat.Prime 17),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 47)]
    ring
  have sys : sig (1*N*m) = 2*D*(geomSum p a*geomSum q b) := by
    have cm : (1*N).Coprime m := ((cop P hp).pow_right _).mul_right ((cop Q (by omega)).pow_right _)
    rw [sig_mul cm,sv]
    unfold m
    rw [sig_mul ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),sigSum P,sigSum Q]
  have dt : D<N := by
    have lo : 1 < p^a := lt_of_lt_of_le (by omega) (Nat.le_self_pow ha.ne' _)
    have s := sig_def hw.1.pos lo (show 1*N*p^a ∣ 1*N*m from Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)) defi
    rw [sv] at s
    clear * - s; omega
  have df : D*geomSum p a < N*p^a := by
    have lo : 1<q^b := by omega
    have ss := sig_def hw.1.pos lo (show 1*N*p^a*q^b ∣ 1*N*m by rw [mul_assoc]) defi
    rw [sig_mul ((cop P hp).pow_right _),sv,sigSum P] at ss
    nlinarith only [ss]
  have cert : certified N D [] := row c hc (by decide) d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
  have lim : 1*N*49^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,gap,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(1*N*m) < sig (1*N*m) := by
      have up : 1*N*m < wt (1*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 80656653 vl (by decide)
  have ratio : N*48^2 < D*49^2 := by
    have t := Nat.mul_le_mul (geomRate (show 48+1≤p by omega) a) (geomRate (show 48+1≤q by omega) b)
    have r : 48^2*(geomSum p a * geomSum q b) ≤ 49^2*(p^a*q^b) := by convert t using 1 <;> ring
    have act := Nat.mul_lt_mul_of_pos_left ab (by decide : 0<48^2)
    by_contra! hbad
    nlinarith only [act,Nat.mul_le_mul_left D r,Nat.mul_le_mul_right (p^a*q^b) hbad]
  have mult : 4 ∣ sig (1*N*m) := by
    rw [sys]
    have x : 2 ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 2) _) _) _) _) _) _
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 2) x) _
  have tiny : sig (1*N*m) ≠ 2*(1*N*m)+2 := by
    intro eq
    rw [sys] at eq
    have e : N*m+1 = D*(geomSum p a*geomSum q b) := by nlinarith only [eq]
    have div : Nat.gcd N D ∣ N*m+1 := by rw [e]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact (gap ratio).not_ge (Nat.le_of_dvd (by decide : 0<1)
      ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mp div))
  have ne : sig (1*N*m) ≠ 2*(1*N*m)+6 := by
    intro eq
    rw [sys] at eq
    unfold m at eq top
    refine bar a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (singlePower hb Q.one_lt)
    · intro u lu
      have t := Nat.mul_le_mul (geomRate lu a) (geomRate (show u+1≤q by omega) b)
      convert t using 1 <;> ring
    · convert top using 1 <;> ring
    · nlinarith only [eq]
  let M := 7^(c-1)*11^(d-1)*17^(e-1)*19^(f-1)*23^(g-1)*47^(h-1)*m
  have en : 1*N*m = 80656653*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel hc,← Nat.sub_add_cancel hd,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
    ring
  rw [en] at hw defi top mult ne tiny
  have small : M < 4000000*4000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have pw : p ≤ 4000000 := by
    have lc : p*p ≤ m := Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
    by_contra! high
    exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
  have bound : bounded (4000000*p) M := bound_prod
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 7) (by omega) _) (bound_pwr (by norm_num : Nat.Prime 11) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 17) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 3 < x) : x.Coprime 3 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have co : (26885551*M).Coprime 3 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 80656653*M = 26885551*M*3 := by ring
  rw [rel] at ne mult tiny
  refine concludeBand rel co bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (26885551*M) := (show Odd 26885551 by decide).mul
    (((((((show Odd 7 by decide).pow.mul (show Odd 11 by decide).pow).mul (show Odd 17 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul (show Odd 47 by decide).pow).mul ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
  rcases smallB pos lo hE oddN mult ne tiny with rfl|rfl
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{3,11},by decide,by decide⟩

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
  closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (19, 1, false), (23, 1, false), (47, 1, false)] 49 2 (10 ^ 21) := by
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
  subst e0
  intro n top hw hd
  have en : n = 3*7^e1*11^e2*17^e3*19^e4*23^e5*47^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e1 e2 e3 e4 e5 e6 a b he1 he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := caseK
