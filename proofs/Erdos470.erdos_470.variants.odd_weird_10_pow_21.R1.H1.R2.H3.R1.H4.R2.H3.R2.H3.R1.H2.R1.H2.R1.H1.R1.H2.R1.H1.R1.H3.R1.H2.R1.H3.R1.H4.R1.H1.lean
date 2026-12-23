import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private lemma z_1_1_1_1_11_49 : safe 73775195 72253440 1 49 24 :=
  scan_sound 73775195 72253440 1 49 [(7,0),(3,0),(149621891,109),(5,0),(3,0),(563518061,88),(155,0),(3,0),(5,0),(393567733,69),(3,0),(280213097,61),(345779239,58),(3,0),(7,0),(168425521,49),(3,0),(1039885445,45),(5,0),(3,0),(626861111,39),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 73775195 72253440 1 := block (n:=24) z_1_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_49 : safe 73775195 72253440 2 49 24 :=
  scan_sound 73775195 72253440 2 49 [(7,0),(3,0),(8602345687,0),(5,0),(3,0),(12378115447,0),(65,0),(3,0),(5,0),(155,0),(3,0),(549002191,0),(35923208431,0),(3,0),(7,0),(75923119999,0),(3,0),(95,0),(5,0),(3,0),(48772757263,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 73775195 72253440 2 := block (n:=24) z_1_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_49 : safe 73775195 72253440 3 49 24 :=
  scan_sound 73775195 72253440 3 49 [(7,0),(3,0),(281320347227,0),(5,0),(3,0),(2932655828981,0),(155,0),(3,0),(5,0),(899767872013,0),(3,0),(5212955841593,0),(2665,0),(3,0),(7,0),(3731567129041,0),(3,0),(65,0),(5,0),(3,0),(2252085675431,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 73775195 72253440 3 := block (n:=24) z_1_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_49 : safe 73775195 72253440 4 49 24 :=
  scan_sound 73775195 72253440 4 49 [(7,0),(3,0),(61094934081103,0),(5,0),(3,0),(205,0),(119600771807599,0),(3,0),(5,0),(68008601022319,0),(3,0),(189411315877759,0),(250381933269439,0),(3,0),(7,0),(309204548027359,0),(3,0),(276039663254575,0),(5,0),(3,0),(721767530444287,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 73775195 72253440 4 := block (n:=24) z_1_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_49 : safe 73775195 72253440 5 49 24 :=
  scan_sound 73775195 72253440 5 49 [(7,0),(3,0),(5054301924740339,0),(5,0),(3,0),(1932539865831101,0),(2015,0),(3,0),(5,0),(155,0),(3,0),(11636068488237833,0),(23100683296920007,0),(3,0),(7,0),(16859785405353841,0),(3,0),(95,0),(5,0),(3,0),(49655774282669591,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 73775195 72253440 5 := block (n:=24) z_1_1_1_1_15_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_49 : safe 73775195 72253440 6 49 8 :=
  scan_sound 73775195 72253440 6 49 [(7,0),(3,0),(187279595353083271,0),(5,0),(3,0),(374856226088226151,0),(721162303230134839,0),(3,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 73775195 72253440 6 := block (n:=8) z_1_1_1_1_16_49 (by decide)
private lemma row_1_1_1_1_1 : certified 73775195 72253440 [] := by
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
private lemma z_1_1_1_1_21_49 : safe 3467434165 3397416960 1 49 25 :=
  scan_sound 3467434165 3397416960 1 49 [(7,0),(3,0),(32794984429,0),(5,0),(3,0),(16676400163,0),(9455,0),(3,0),(5,0),(7504975643,0),(3,0),(23963972839,0),(15972728201,0),(3,0),(7,0),(41354073503,0),(3,0),(28358387083,0),(5,0),(3,0),(9909944953,0),(7,0),(3,0),(5,0),(40741145009,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 3467434165 3397416960 1 := block (n:=25) z_1_1_1_1_21_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_49 : safe 3467434165 3397416960 2 49 25 :=
  scan_sound 3467434165 3397416960 2 49 [(7,0),(3,0),(64772261849,0),(5,0),(3,0),(2194104190265,0),(3965,0),(3,0),(5,0),(155,0),(3,0),(1905991759457,0),(1758917290817,0),(3,0),(7,0),(538416284081,0),(3,0),(95,0),(5,0),(3,0),(2488280278817,0),(7,0),(3,0),(5,0),(2089579262801,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 3467434165 3397416960 2 := block (n:=25) z_1_1_1_1_22_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_49 : safe 3467434165 3397416960 3 49 25 :=
  scan_sound 3467434165 3397416960 3 49 [(7,0),(3,0),(80834386933141,0),(5,0),(3,0),(137597230433563,0),(9455,0),(3,0),(5,0),(21885948907139,0),(3,0),(234457764294679,0),(2665,0),(3,0),(7,0),(301117885115903,0),(3,0),(65,0),(5,0),(3,0),(182278573702153,0),(7,0),(3,0),(5,0),(430217895497969,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 3467434165 3397416960 3 := block (n:=25) z_1_1_1_1_23_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_49 : safe 3467434165 3397416960 4 49 25 :=
  scan_sound 3467434165 3397416960 4 49 [(7,0),(3,0),(919537277998049,0),(5,0),(3,0),(205,0),(305,0),(3,0),(5,0),(6521631392625857,0),(3,0),(8339027895538097,0),(19131810181915505,0),(3,0),(7,0),(2879173472541521,0),(3,0),(9774392295439361,0),(5,0),(3,0),(21447129166717745,0),(7,0),(3,0),(5,0),(155,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 3467434165 3397416960 4 := block (n:=25) z_1_1_1_1_24_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_49 : safe 3467434165 3397416960 5 49 10 :=
  scan_sound 3467434165 3397416960 5 49 [(7,0),(3,0),(22282572023876221,0),(5,0),(3,0),(489551418989924563,0),(122915,0),(3,0),(5,0),(155,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 3467434165 3397416960 5 := block (n:=10) z_1_1_1_1_25_49 (by decide)
private lemma b_1_1_1_1_26 : barrier 3467434165 3397416960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 3467434165 3397416960 [] := by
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

private lemma row_1_1_1_1 : certified 1569685 1505280 [47] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 8302705808479 (by decide)) (takeCase (fun _ => quick 50564155132625 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_49 : safe 3024782995 2964111360 1 49 26 :=
  scan_sound 3024782995 2964111360 1 49 [(7,0),(3,0),(25152982219,0),(5,0),(3,0),(22353903781,0),(155,0),(3,0),(5,0),(360544493,0),(3,0),(13666208833,0),(33122915279,0),(3,0),(7,0),(5738731721,0),(3,0),(22146899197,0),(5,0),(3,0),(33203031391,0),(7,0),(3,0),(5,0),(23827472231,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 3024782995 2964111360 1 := block (n:=26) z_1_1_1_2_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_49 : safe 3024782995 2964111360 2 49 26 :=
  scan_sound 3024782995 2964111360 2 49 [(7,0),(3,0),(452518344959,0),(5,0),(3,0),(2076010419359,0),(65,0),(3,0),(5,0),(155,0),(3,0),(974566857527,0),(618872939351,0),(3,0),(7,0),(2112973764455,0),(3,0),(95,0),(5,0),(3,0),(3456173884535,0),(7,0),(3,0),(5,0),(915385996487,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 3024782995 2964111360 2 := block (n:=26) z_1_1_1_2_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_49 : safe 3024782995 2964111360 3 49 26 :=
  scan_sound 3024782995 2964111360 3 49 [(7,0),(3,0),(55448225538787,0),(5,0),(3,0),(97618706266861,0),(155,0),(3,0),(5,0),(103944204257093,0),(3,0),(194845592597905,0),(2665,0),(3,0),(7,0),(253626561771881,0),(3,0),(65,0),(5,0),(3,0),(129818332860751,0),(7,0),(3,0),(5,0),(107526416090663,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 3024782995 2964111360 3 := block (n:=26) z_1_1_1_2_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_49 : safe 3024782995 2964111360 4 49 26 :=
  scan_sound 3024782995 2964111360 4 49 [(7,0),(3,0),(588777217780151,0),(5,0),(3,0),(205,0),(6022017446133719,0),(3,0),(5,0),(10668497656595927,0),(3,0),(12278569352732519,0),(1569887004123047,0),(3,0),(7,0),(12767279250506951,0),(3,0),(28067360357155991,0),(5,0),(3,0),(15165740627028455,0),(7,0),(3,0),(5,0),(155,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 3024782995 2964111360 4 := block (n:=26) z_1_1_1_2_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_49 : safe 3024782995 2964111360 5 49 11 :=
  scan_sound 3024782995 2964111360 5 49 [(7,0),(3,0),(235508579255818171,0),(5,0),(3,0),(135239571979101301,0),(2015,0),(3,0),(5,0),(155,0),(3,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 3024782995 2964111360 5 := block (n:=11) z_1_1_1_2_15_49 (by decide)
private lemma b_1_1_1_2_16 : barrier 3024782995 2964111360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 3024782995 2964111360 [] := by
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

private lemma row_1_1_1_2 : certified 64357085 61752320 [47] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 19954386345 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 2262735431967047 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 2638640485 2531880960 [47] := branch (takeCase (fun _ => quick 12486277807 (by decide)) (takeCase (fun _ => quick 870640147841 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 108184259885 103807155200 [47] := branch (takeCase (fun _ => quick 608281894679 (by decide)) (takeCase (fun _ => quick 35895762726297 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 4435554655285 4256093399040 [47] := branch (takeCase (fun _ => quick 25425171483967 (by decide)) (takeCase (fun _ => quick 1863659429801969 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 181857740866685 174499829396480 [47] := branch (takeCase (fun _ => quick 1445413442875175 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 38285 35840 [41, 47] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_49 : safe 2287031045 2242114560 1 49 27 :=
  scan_sound 2287031045 2242114560 1 49 [(7,0),(3,0),(21855840029,1),(5,0),(3,0),(21730919411,0),(155,0),(3,0),(5,0),(5402394475,0),(3,0),(21089679479,0),(3987802873,0),(3,0),(7,0),(6466289071,0),(3,0),(10001372891,0),(5,0),(3,0),(39950881001,1),(7,0),(3,0),(5,0),(43507125409,1),(3,0),(44341413485,1)] (by decide)
private lemma b_1_1_2_1_11 : barrier 2287031045 2242114560 1 := block (n:=27) z_1_1_2_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_49 : safe 2287031045 2242114560 2 49 27 :=
  scan_sound 2287031045 2242114560 2 49 [(7,0),(3,0),(455790071881,0),(5,0),(3,0),(934456047529,0),(65,0),(3,0),(5,0),(155,0),(3,0),(1260554894929,0),(308115025201,0),(3,0),(7,0),(1776727752865,0),(3,0),(95,0),(5,0),(3,0),(923021085457,0),(7,0),(3,0),(5,0),(3366990473281,0),(3,0),(1782587111785,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 2287031045 2242114560 2 := block (n:=27) z_1_1_2_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_49 : safe 2287031045 2242114560 3 49 27 :=
  scan_sound 2287031045 2242114560 3 49 [(7,0),(3,0),(35393651798597,0),(5,0),(3,0),(50639136816491,0),(155,0),(3,0),(5,0),(6175698329683,0),(3,0),(30009769181351,0),(2665,0),(3,0),(7,0),(21339476709391,0),(3,0),(65,0),(5,0),(3,0),(246639627086201,0),(7,0),(3,0),(5,0),(85219970699233,0),(3,0),(114145986702005,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 2287031045 2242114560 3 := block (n:=27) z_1_1_2_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_49 : safe 2287031045 2242114560 4 49 27 :=
  scan_sound 2287031045 2242114560 4 49 [(7,0),(3,0),(2492171768884177,0),(5,0),(3,0),(205,0),(574737010220209,0),(3,0),(5,0),(9027823838570161,0),(3,0),(1892450964343969,0),(3724219498547809,0),(3,0),(7,0),(9978181339593793,0),(3,0),(11222670776573425,0),(5,0),(3,0),(752608018024993,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 2287031045 2242114560 4 := block (n:=27) z_1_1_2_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_49 : safe 2287031045 2242114560 5 49 12 :=
  scan_sound 2287031045 2242114560 5 49 [(7,0),(3,0),(164157818324379821,0),(5,0),(3,0),(182989342332399011,0),(2015,0),(3,0),(5,0),(155,0),(3,0),(118630610177271767,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 2287031045 2242114560 5 := block (n:=12) z_1_1_2_1_15_49 (by decide)
private lemma b_1_1_2_1_16 : barrier 2287031045 2242114560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 2287031045 2242114560 [] := by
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

private lemma row_1_1_2_1 : certified 48660235 46710720 [47] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 2273897615 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 940985099244481 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 1995069635 1916251680 [47] := branch (takeCase (fun _ => quick 10390491929 (by decide)) (takeCase (fun _ => quick 319688769271 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 81797855035 78567431040 [47] := branch (takeCase (fun _ => quick 599453985649 (by decide)) (takeCase (fun _ => quick 12117153662687 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 3353712056435 3221265784800 [47] := branch (takeCase (fun _ => quick 16821312358409 (by decide)) (takeCase (fun _ => quick 242583379765927 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 137502194313835 132071898288960 [47] := branch (takeCase (fun _ => quick 800897079173857 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 1186835 1112160 [41, 47] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_3_1 : certified 1508467285 1448079360 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2015 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 61847158685 59405731840 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 2535733506085 2435669483520 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 103965073749485 99862483302400 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 36791885 34478080 [41, 47] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 46762485835 44890507200 [47] := branch (takeCase (fun _ => quick 123219847489 (by decide)) (takeCase (fun _ => quick 20213665204367 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 1917261919235 1841579616800 [47] := branch (takeCase (fun _ => quick 2920293961049 (by decide)) (takeCase (fun _ => quick 450739766944567 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 78607738688635 75505833110400 [47] := branch (takeCase (fun _ => quick 484095628387249 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 1140548435 1068821600 [41, 47] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 1449637060885 1391605770240 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 59435119496285 57088970050560 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 2436839899347685 2340680905543680 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 35357001485 33133470720 [41, 47] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 44938748887435 43139778924480 [47] := branch (takeCase (fun _ => quick 253248916682113 (by decide)) (takeCase (fun _ => quick 15902672168784911 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 1842488704384835 1769758073497120 [47] := branch (takeCase (fun _ => quick 1688477868082073 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 1096067046035 1027137593440 [41, 47] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 1393101215510485 1337333146705920 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 33978078427085 31841265397760 [41, 47] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 1053320431239635 987079227331680 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 32652933368428685 30599456047283200 [41, 47] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [31, 41, 47] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_49 : safe 1401728705 1376428032 1 49 31 :=
  scan_sound 1401728705 1376428032 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(14976994175,1),(31,0),(3,0),(5,0),(32499776215,0),(3,0),(79212123923,0),(100874874397,1),(3,0),(7,0),(20872615723,1),(3,0),(55620668423,0),(5,0),(3,0),(3897030605,0),(7,0),(3,0),(5,0),(21568520293,0),(3,0),(137860612193,0),(13,0),(3,0),(113690157071,0),(13637781049,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1401728705 1376428032 1 := block (n:=31) z_1_2_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_49 : safe 1401728705 1376428032 2 49 31 :=
  scan_sound 1401728705 1376428032 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(3858591584653,0),(13,0),(3,0),(5,0),(31,0),(3,0),(6841323234517,0),(2794173179701,0),(3,0),(7,0),(2520730437733,0),(3,0),(19,0),(5,0),(3,0),(6468621452437,0),(7,0),(3,0),(5,0),(7514256502405,0),(3,0),(13669322570317,0),(3634403270677,0),(3,0),(13,0),(2180349236605,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1401728705 1376428032 2 := block (n:=31) z_1_2_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_49 : safe 1401728705 1376428032 3 49 31 :=
  scan_sound 1401728705 1376428032 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(52042075201751,0),(31,0),(3,0),(5,0),(23129522286943,0),(3,0),(59084188064771,0),(2665,0),(3,0),(7,0),(90568500292363,0),(3,0),(65,0),(5,0),(3,0),(128662655311517,0),(7,0),(3,0),(5,0),(50761846263973,0),(3,0),(1284960887033801,0),(65,0),(3,0),(339268350549767,0),(65,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1401728705 1376428032 3 := block (n:=31) z_1_2_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_49 : safe 1401728705 1376428032 4 49 31 :=
  scan_sound 1401728705 1376428032 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(41,0),(3206894810514613,0),(3,0),(5,0),(26351733943015093,0),(3,0),(5093098159259749,0),(14115888625734949,0),(3,0),(7,0),(30260070564355717,0),(3,0),(7449442352656117,0),(5,0),(3,0),(84194262955263973,0),(7,0),(3,0),(5,0),(31,0),(3,0),(155,0),(149857783908749029,0),(3,0),(143738781910029013,0),(31,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1401728705 1376428032 4 := block (n:=31) z_1_2_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_49 : safe 1401728705 1376428032 5 49 15 :=
  scan_sound 1401728705 1376428032 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(35418395150682095,0),(403,0),(3,0),(5,0),(31,0),(3,0),(1391401058275777523,0),(2534595887027152381,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1401728705 1376428032 5 := block (n:=15) z_1_2_1_1_15_49 (by decide)
private lemma b_1_2_1_1_16 : barrier 1401728705 1376428032 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1401728705 1376428032 [] := by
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

private lemma row_1_2_1_1 : certified 29824015 28675584 [47] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 51865076171 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (takeCase (fun _ => quick 5535566916746245 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 1222784615 1176381696 [47] := branch (takeCase (fun _ => quick 20319709373 (by decide)) (takeCase (fun _ => quick 2580587805139 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 50134169215 48232332288 [47] := branch (takeCase (fun _ => quick 1704959526517 (by decide)) (takeCase (fun _ => quick 106530186767003 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 2055500937815 1977526306560 [47] := branch (takeCase (fun _ => quick 5979837017453 (by decide)) (takeCase (fun _ => quick 28031389011235 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 84275538450415 81078579251712 [47] := branch (takeCase (fun _ => quick 1886742741711781 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 727415 682752 [41, 47] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_49 : safe 43453589855 42712282368 1 49 34 :=
  scan_sound 43453589855 42712282368 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(211359673505,0),(31,0),(3,0),(5,0),(2458161120841,0),(3,0),(2045352032909,0),(2134419731011,0),(3,0),(7,0),(168664131445,0),(3,0),(391079143193,0),(5,0),(3,0),(50850968723,0),(7,0),(3,0),(5,0),(1586060570875,0),(3,0),(4089366383999,0),(13,0),(3,0),(710524270097,0),(608144004775,0),(3,0),(19,0),(5,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 43453589855 42712282368 1 := block (n:=34) z_1_2_2_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_49 : safe 43453589855 42712282368 2 49 34 :=
  scan_sound 43453589855 42712282368 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(48917832922579,0),(13,0),(3,0),(5,0),(31,0),(3,0),(47611493495947,0),(198815711365675,0),(3,0),(7,0),(263961336714235,0),(3,0),(19,0),(5,0),(3,0),(161750065033675,0),(7,0),(3,0),(5,0),(369557293861339,0),(3,0),(319792669566739,0),(113102989143115,0),(3,0),(13,0),(123889223536867,0),(3,0),(13,0),(5,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 43453589855 42712282368 2 := block (n:=34) z_1_2_2_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_49 : safe 43453589855 42712282368 3 49 34 :=
  scan_sound 43453589855 42712282368 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(570196146706505,0),(31,0),(3,0),(5,0),(1432141377271489,0),(3,0),(10921245874583453,0),(2665,0),(3,0),(7,0),(552095170062229,0),(3,0),(65,0),(5,0),(3,0),(760949529773507,0),(7,0),(3,0),(5,0),(288512770294459,0),(3,0),(13010267836091159,0),(65,0),(3,0),(10339135662287897,0),(65,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 43453589855 42712282368 3 := block (n:=34) z_1_2_2_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_49 : safe 43453589855 42712282368 4 49 23 :=
  scan_sound 43453589855 42712282368 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(41,0),(3435554058592171,0),(3,0),(5,0),(808797483272995243,0),(3,0),(96395727812022523,0),(498639716852771899,0),(3,0),(7,0),(72681881848104667,0),(3,0),(772946299880999275,0),(5,0),(3,0),(2144256667847523451,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 43453589855 42712282368 4 := block (n:=23) z_1_2_2_1_14_49 (by decide)
private lemma b_1_2_2_1_15 : barrier 43453589855 42712282368 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 43453589855 42712282368 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 43453589855 42712282368 [] := by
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

private lemma row_1_2_2_1 : certified 924544465 889839216 [47] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 1986291821957 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 37906323065 36504594504 [47] := branch (takeCase (fun _ => quick 397513531811 (by decide)) (takeCase (fun _ => quick 34958111851549 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 1554159245665 1496709561312 [47] := branch (takeCase (fun _ => quick 46040637826795 (by decide)) (takeCase (fun _ => quick 1959631040763461 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 63720529072265 61365113200440 [47] := branch (takeCase (fun _ => quick 139799876094323 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 2612541691962865 2515969662404688 [47] := branch (takeCase (fun _ => quick 101690246323068091 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 22549865 21186648 [41, 47] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 28660878415 27585911808 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 1175096015015 1131679191552 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 48178936615615 46399503661056 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 1975336401240215 1902380306910720 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 699045815 656807424 [41, 47] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 888487230865 855164162160 [47] := branch (takeCase (fun _ => quick 6858572274139 (by decide)) (takeCase (fun _ => quick 201353317938389 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 36427976465465 35082091700040 [47] := branch (takeCase (fun _ => quick 290510711600867 (by decide)) (takeCase (fun _ => quick 6921234566789605 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 1493547035084065 1438386120753120 [47] := branch (takeCase (fun _ => quick 11033752305833899 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 21670420265 20361051480 [41, 47] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 27543104156815 26510089923072 [47] := branch (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 1129267270429415 1087544879463168 [47] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 671783028215 631192617216 [41, 47] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 853836228861265 821812788511344 [47] := branch (takeCase (fun _ => quick 34757652733191835 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 20825273874665 19566971155032 [41, 47] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 645583490114615 606576105827328 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 20013088193553065 18803859280668504 [41, 47] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [31, 41, 47] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_49 : safe 26632845395 26155745280 1 49 32 :=
  scan_sound 26632845395 26155745280 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(40012754021,0),(155,0),(3,0),(5,0),(276024122029,0),(3,0),(332088634625,0),(188843589391,0),(3,0),(7,0),(98748702601,0),(3,0),(8022411965,0),(5,0),(3,0),(358027338911,0),(7,0),(3,0),(5,0),(192597294247,0),(3,0),(235934536763,0),(65,0),(3,0),(132357240725,0),(209307755011,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 26632845395 26155745280 1 := block (n:=32) z_1_3_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_49 : safe 26632845395 26155745280 2 49 32 :=
  scan_sound 26632845395 26155745280 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(12256285121503,0),(65,0),(3,0),(5,0),(155,0),(3,0),(197714072695,0),(23674969568407,0),(3,0),(7,0),(4245499729063,0),(3,0),(95,0),(5,0),(3,0),(20887122472375,0),(7,0),(3,0),(5,0),(38510145550855,0),(3,0),(21269546575903,0),(50384424440887,0),(3,0),(65,0),(51931776894511,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 26632845395 26155745280 2 := block (n:=32) z_1_3_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_49 : safe 26632845395 26155745280 3 49 32 :=
  scan_sound 26632845395 26155745280 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(44616287935661,0),(155,0),(3,0),(5,0),(915540489513733,0),(3,0),(1725712883110481,0),(2665,0),(3,0),(7,0),(2081464116623401,0),(3,0),(65,0),(5,0),(3,0),(1713851790793871,0),(7,0),(3,0),(5,0),(3615877962167143,0),(3,0),(2141411728163891,0),(65,0),(3,0),(961142358297533,0),(65,0),(3,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 26632845395 26155745280 3 := block (n:=32) z_1_3_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_49 : safe 26632845395 26155745280 4 49 28 :=
  scan_sound 26632845395 26155745280 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(205,0),(25584620861501719,0),(3,0),(5,0),(104406895164192535,0),(3,0),(125930929926782119,0),(15743495514434791,0),(3,0),(7,0),(128928620355807751,0),(3,0),(151483410741020119,0),(5,0),(3,0),(202774647299680039,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(151466114062910503,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 26632845395 26155745280 4 := block (n:=28) z_1_3_1_1_14_49 (by decide)
private lemma b_1_3_1_1_15 : barrier 26632845395 26155745280 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 26632845395 26155745280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 26632845395 26155745280 [] := by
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

private lemma row_1_3_1_1 : certified 566656285 544911360 [47] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 89891367017 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 2945200478152327 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_2 : certified 23232907685 22354339840 [47] := branch (takeCase (fun _ => quick 65234669039 (by decide)) (takeCase (fun _ => quick 975371314753 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_3 : certified 952549215085 916540907520 [47] := branch (takeCase (fun _ => quick 1668668981335 (by decide)) (takeCase (fun _ => quick 262712227516505 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4 : certified 39054517818485 37578190182400 [47] := branch (takeCase (fun _ => quick 180606121249919 (by decide)) (takeCase (fun _ => quick 4017992930872497 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 1601235230557885 1540705810452480 [47] := branch (takeCase (fun _ => quick 3397550628904039 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 13820885 12974080 [41, 47] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 17566344835 16909280640 [47] := branch (takeCase (fun _ => quick 148877879257 (by decide)) (takeCase (fun _ => quick 1458157247735 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 720220138235 693683108160 [47] := branch (takeCase (fun _ => quick 5906678714417 (by decide)) (takeCase (fun _ => quick 295460519353567 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 29529025667635 28441410036480 [47] := branch (takeCase (fun _ => quick 200909333039305 (by decide)) (takeCase (fun _ => quick 11430580891997063 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 1210690052373035 1166098214097600 [47] := branch (takeCase (fun _ => quick 6090219874315169 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 428447435 402601920 [41, 47] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 544556689885 524204728320 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 22326824285285 21504874926080 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 915399795696685 881712353034240 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 13281870485 12481064960 [41, 47] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 16881257386435 16250363606400 [47] := branch (takeCase (fun _ => quick 106172533768729 (by decide)) (takeCase (fun _ => quick 3380536707642167 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 692131552843835 666651821281600 [47] := branch (takeCase (fun _ => quick 5268839811987569 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 411737985035 386913419200 [41, 47] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 523318978979485 503761288826880 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 12763877536085 11994316400640 [41, 47] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 395680203618635 371823808825280 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 12266086312177685 11526538073989120 [41, 47] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [31, 41, 47] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (capEnd (by decide)))))))))

private lemma row_1_4_1_1 : certified 10766469415 10353391104 [47] := branch (takeCase (fun _ => quick 465537353341 (by decide)) (takeCase (fun _ => quick 7861740635411 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 441425246015 424735544576 [47] := branch (takeCase (fun _ => quick 8582663720501 (by decide)) (takeCase (fun _ => quick 950352170788827 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 18098435086615 17414403836928 [47] := branch (takeCase (fun _ => quick 257674144378669 (by decide)) (takeCase (fun _ => quick 20928703379057507 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 742035838551215 713990803823360 [47] := branch (takeCase (fun _ => quick 5051729879234405 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 262596815 246509312 [41, 47] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 333760551865 321278667696 [47] := branch (takeCase (fun _ => quick 11395565029603 (by decide)) (takeCase (fun _ => quick 101780189255021 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 13684182626465 13180074867624 [47] := branch (takeCase (fun _ => quick 546294954392363 (by decide)) (takeCase (fun _ => quick 7172049502644757 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 561051487685065 540390719064672 [47] := branch (takeCase (fun _ => quick 5633726263463731 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 8140501265 7649492088 [41, 47] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 10346577107815 9959962242048 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 424209661420415 408595593882112 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 252355539215 237141958144 [41, 47] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 320743890342265 308759153046960 [47] := branch (takeCase (fun _ => quick 1912062730193059 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 7823021715665 7351408405880 [41, 47] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 242513673185615 227893668285696 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 7517923868754065 7064703724559992 [41, 47] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [31, 41, 47] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (capEnd (by decide))))))))

private lemma row_1_5_1_1 : certified 204562918885 196714506240 [47] := branch (takeCase (fun _ => quick 791925526831 (by decide)) (takeCase (fun _ => quick 14258142648065 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 8387079674285 8069978434560 [47] := branch (takeCase (fun _ => quick 53444507652503 (by decide)) (takeCase (fun _ => quick 1097520953270041 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 343870266645685 330873799495680 [47] := branch (takeCase (fun _ => quick 51458458254271 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 4989339485 4683678720 [41, 47] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 6341450485435 6104297021760 [47] := branch (takeCase (fun _ => quick 49317759308017 (by decide)) (takeCase (fun _ => quick 1964554896473951 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 259999469902835 250421518297440 [47] := branch (takeCase (fun _ => quick 1988813028849545 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 154669524035 145340405280 [41, 47] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 196584965048485 189239355002880 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 4794755245085 4505698928640 [41, 47] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 148637412597635 139676813152800 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 4607759790526685 4329981354101760 [41, 47] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [31, 41, 47] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (capEnd (by decide)))))))

private lemma row_1_6_1_1 : certified 3886695458815 3737575693824 [47] := branch (takeCase (fun _ => quick 127233696302581 (by decide)) (takeCase (fun _ => quick 1839288177556763 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 159354513811415 153329593344256 [47] := branch (takeCase (fun _ => quick 3045047096656109 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 94797450215 88989897472 [41, 47] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 120487559223265 115981645748976 [47] := branch (takeCase (fun _ => quick 865314092815723 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 2938720956665 2761467755928 [41, 47] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 91100349656615 85608281368064 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_4 : certified 2824110839355065 2653859503344280 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 87547436020007015 82269647384606976 [41, 47] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [31, 41, 47] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 73847213717485 71013938257920 [47] := branch (takeCase (fun _ => quick 504770782139095 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1801151554085 1690808053760 [41, 47] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2_1 : certified 2289263625242035 2203651271566080 [47] := branch (takeCase (fun _ => quick 1322710315181641 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 55835698176635 52467887418240 [41, 47] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 1730906643475685 1626557347717120 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 53658105947746235 50423330616982400 [41, 47] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [31, 41, 47] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1403097060632215 1349264826975744 [47] := branch (takeCase (fun _ => quick 13954280476385965 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 34221879527615 32125353023232 [41, 47] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 1060878265356065 996889861002168 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 32887226226038015 30904589608349184 [41, 47] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [31, 41, 47] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 650215711024685 610381707443200 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 20156687041765235 18940907359096800 [41, 47] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [31, 41, 47] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 12354098509469015 11597252441422592 [41, 47] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [31, 41, 47] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 31, 41, 47] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_49 : safe 959077535 944455680 1 49 41 :=
  scan_sound 959077535 944455680 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(9225040777,1),(3,0),(9397034189,1),(5449735171,0),(3,0),(7,0),(10893847477,1),(3,0),(10851311705,0),(5,0),(3,0),(8566186067,0),(7,0),(3,0),(5,0),(16291641019,1),(3,0),(12160357439,0),(65,0),(3,0),(7951323473,0),(12661142887,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11226584485,0),(3,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 959077535 944455680 1 := block (n:=41) z_2_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_49 : safe 959077535 944455680 2 49 41 :=
  scan_sound 959077535 944455680 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(155,0),(3,0),(134417987659,0),(485382558187,0),(3,0),(7,0),(785767214779,0),(3,0),(95,0),(5,0),(3,0),(38099447947,0),(7,0),(3,0),(5,0),(783974644891,0),(3,0),(1918109773267,0),(740240327947,0),(3,0),(65,0),(1128747626659,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(134552115163,0),(3,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 959077535 944455680 2 := block (n:=41) z_2_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_49 : safe 959077535 944455680 3 49 41 :=
  scan_sound 959077535 944455680 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(39753727234561,0),(3,0),(5156937166301,0),(2665,0),(3,0),(7,0),(25186538193877,0),(3,0),(65,0),(5,0),(3,0),(23326798216067,0),(7,0),(3,0),(5,0),(75332630875771,0),(3,0),(95710870382039,0),(65,0),(3,0),(208043234733401,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(34900725562021,0),(3,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 959077535 944455680 3 := block (n:=41) z_2_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_49 : safe 959077535 944455680 4 49 41 :=
  scan_sound 959077535 944455680 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(3630510172312171,0),(3,0),(651030268786363,0),(1173750528956923,0),(3,0),(7,0),(4167766716492955,0),(3,0),(3919259013112363,0),(5,0),(3,0),(9003551143771963,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(2905147673311291,0),(3,0),(17161294912318027,0),(155,0),(3,0),(23224439132826523,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(24159800862716635,0),(3,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 959077535 944455680 4 := block (n:=41) z_2_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_49 : safe 959077535 944455680 5 49 18 :=
  scan_sound 959077535 944455680 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(155,0),(3,0),(223060610707301357,0),(240091223668723747,0),(3,0),(7,0),(192574709808795637,0),(3,0),(95,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 959077535 944455680 5 := block (n:=18) z_2_1_1_1_15_49 (by decide)
private lemma b_2_1_1_1_16 : barrier 959077535 944455680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 959077535 944455680 [] := by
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
private lemma z_2_1_1_1_21_49 : safe 45076644145 44409093120 1 49 43 :=
  scan_sound 45076644145 44409093120 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(399665529287,0),(3,0),(59905611715,0),(291868358765,0),(3,0),(7,0),(163569030491,0),(3,0),(519947759095,0),(5,0),(3,0),(6474444061,0),(7,0),(3,0),(5,0),(120580025141,0),(3,0),(118618620145,0),(65,0),(3,0),(804748961407,0),(493379074121,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(848100171371,0),(3,0),(1042961245831,0),(7,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 45076644145 44409093120 1 := block (n:=43) z_2_1_1_1_21_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_49 : safe 45076644145 44409093120 2 49 43 :=
  scan_sound 45076644145 44409093120 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(39966275436197,0),(21093694016261,0),(3,0),(7,0),(11699313193781,0),(3,0),(95,0),(5,0),(3,0),(54295827543653,0),(7,0),(3,0),(5,0),(3532635864917,0),(3,0),(63022250396573,0),(65008353626597,0),(3,0),(65,0),(77807872321997,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(77997997227029,0),(3,0),(46563742757549,0),(7,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 45076644145 44409093120 2 := block (n:=43) z_2_1_1_1_22_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_49 : safe 45076644145 44409093120 3 49 43 :=
  scan_sound 45076644145 44409093120 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(2944177485382579,0),(2665,0),(3,0),(7,0),(2055275227567931,0),(3,0),(65,0),(5,0),(3,0),(3897671551934701,0),(7,0),(3,0),(5,0),(7500722266294133,0),(3,0),(7200468430680793,0),(65,0),(3,0),(6663813493211383,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5996699698350443,0),(3,0),(19746704662302991,0),(7,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 45076644145 44409093120 3 := block (n:=43) z_2_1_1_1_23_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_49 : safe 45076644145 44409093120 4 49 23 :=
  scan_sound 45076644145 44409093120 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(23351256099453749,0),(128316069211595765,0),(3,0),(7,0),(112302725581420373,0),(3,0),(109254300712251077,0),(5,0),(3,0),(289489746739777205,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 45076644145 44409093120 4 := block (n:=23) z_2_1_1_1_24_49 (by decide)
private lemma b_2_1_1_1_25 : barrier 45076644145 44409093120 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 45076644145 44409093120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 45076644145 44409093120 [] := by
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

private lemma row_2_1_1_1 : certified 20405905 19676160 [47] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 245226347749147 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_49 : safe 39322178935 38745169920 1 49 44 :=
  scan_sound 39322178935 38745169920 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(197581601797,0),(93660139595,0),(3,0),(7,0),(607595679917,0),(3,0),(210468250801,0),(5,0),(3,0),(162322938907,0),(7,0),(3,0),(5,0),(352327650371,0),(3,0),(128306208295,0),(65,0),(3,0),(227570158825,0),(634448821007,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(28453480733,0),(3,0),(120573079969,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 39322178935 38745169920 1 := block (n:=44) z_2_1_1_2_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_49 : safe 39322178935 38745169920 2 49 44 :=
  scan_sound 39322178935 38745169920 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(32601004266323,0),(35773583815667,0),(3,0),(7,0),(47579403068483,0),(3,0),(95,0),(5,0),(3,0),(51540474745235,0),(7,0),(3,0),(5,0),(16606696480547,0),(3,0),(25635995454875,0),(77860490301971,0),(3,0),(65,0),(120918668267,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(36002296948835,0),(3,0),(31342864376843,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 39322178935 38745169920 2 := block (n:=44) z_2_1_1_2_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_49 : safe 39322178935 38745169920 3 49 44 :=
  scan_sound 39322178935 38745169920 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(189993009571477,0),(2665,0),(3,0),(7,0),(588801523493837,0),(3,0),(65,0),(5,0),(3,0),(3212527311283147,0),(7,0),(3,0),(5,0),(4093418659470851,0),(3,0),(2369397591586303,0),(65,0),(3,0),(1357602615011761,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11093207641523741,0),(3,0),(13378294684887001,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 39322178935 38745169920 3 := block (n:=44) z_2_1_1_2_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_49 : safe 39322178935 38745169920 4 49 24 :=
  scan_sound 39322178935 38745169920 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13705673000160323,0),(160681251621961091,0),(3,0),(7,0),(269027450647711523,0),(3,0),(49569290379651635,0),(5,0),(3,0),(139855910917554371,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 39322178935 38745169920 4 := block (n:=24) z_2_1_1_2_14_49 (by decide)
private lemma b_2_1_1_2_15 : barrier 39322178935 38745169920 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 39322178935 38745169920 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 39322178935 38745169920 [] := by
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

private lemma row_2_1_1_2 : certified 836642105 807191040 [47] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 299123522317 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 34302326305 33095301120 [47] := branch (takeCase (fun _ => quick 4833426091 (by decide)) (takeCase (fun _ => quick 14773845258821 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1406395378505 1356907814400 [47] := branch (takeCase (fun _ => quick 6305335709363 (by decide)) (takeCase (fun _ => quick 519235119186109 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 57662210518705 55633220858880 [47] := branch (takeCase (fun _ => quick 461277123666811 (by decide)) (takeCase (fun _ => quick 10952750581273205 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6 : certified 2364150631266905 2280962055682560 [47] := branch (takeCase (fun _ => quick 3259085868542723 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 497705 468480 [41, 47] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_49 : safe 29731403585 29307640320 1 49 46 :=
  scan_sound 29731403585 29307640320 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(336372450707,0),(239153551261,0),(3,0),(7,0),(292218685867,0),(3,0),(76725278855,0),(5,0),(3,0),(212624620877,0),(7,0),(3,0),(5,0),(287301887461,0),(3,0),(316548046817,0),(65,0),(3,0),(339554482319,0),(508632211897,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(317650510267,0),(3,0),(769714384919,0),(7,0),(3,0),(600461777501,0),(404759172847,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 29731403585 29307640320 1 := block (n:=46) z_2_1_2_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_49 : safe 29731403585 29307640320 2 49 46 :=
  scan_sound 29731403585 29307640320 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11573495233621,0),(10540376457397,0),(3,0),(7,0),(35770149644773,0),(3,0),(95,0),(5,0),(3,0),(4551527557141,0),(7,0),(3,0),(5,0),(52541227759621,0),(3,0),(2802565121485,0),(35320441798549,0),(3,0),(65,0),(30659490166525,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(54000328477381,0),(3,0),(12334280002525,0),(7,0),(3,0),(56103998411317,0),(65,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 29731403585 29307640320 2 := block (n:=46) z_2_1_2_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_49 : safe 29731403585 29307640320 3 49 46 :=
  scan_sound 29731403585 29307640320 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(489778840306307,0),(2665,0),(3,0),(7,0),(2089552584338827,0),(3,0),(65,0),(5,0),(3,0),(895557813792797,0),(7,0),(3,0),(5,0),(4266788634299941,0),(3,0),(5969859150138185,0),(65,0),(3,0),(2412236947080071,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10382309198798011,0),(3,0),(7608674596586015,0),(7,0),(3,0),(2946233398873421,0),(7848480711883687,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 29731403585 29307640320 3 := block (n:=46) z_2_1_2_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_49 : safe 29731403585 29307640320 4 49 27 :=
  scan_sound 29731403585 29307640320 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(110708335577605093,0),(100313496745420453,0),(3,0),(7,0),(26913810287045125,0),(3,0),(170113428943142005,0),(5,0),(3,0),(317125385585754469,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 29731403585 29307640320 4 := block (n:=27) z_2_1_2_1_14_49 (by decide)
private lemma b_2_1_2_1_15 : barrier 29731403585 29307640320 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 29731403585 29307640320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 29731403585 29307640320 [] := by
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

private lemma row_2_1_2_1 : certified 632583055 610575840 [47] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 156112853579 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 25935905255 25048146960 [47] := branch (takeCase (fun _ => quick 77314566461 (by decide)) (takeCase (fun _ => quick 10442565346579 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_3 : certified 1063372115455 1026988562880 [47] := branch (takeCase (fun _ => quick 4803671976949 (by decide)) (takeCase (fun _ => quick 143378035718747 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 43598256733655 42106545615600 [47] := branch (takeCase (fun _ => quick 94066401706733 (by decide)) (takeCase (fun _ => quick 12306429925629859 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 1787528526079855 1726368384777120 [47] := branch (takeCase (fun _ => quick 10741144350809893 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 15428855 14537520 [41, 47] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 19610074705 18928465920 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 2015 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 804013062905 776517780480 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 32964535579105 31837679677440 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 1351545958743305 1305345317452800 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 478294505 450677760 [41, 47] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 607912315855 586783058400 [47] := branch (takeCase (fun _ => quick 3099523912453 (by decide)) (takeCase (fun _ => quick 87396745051499 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 24924404950055 24072076419600 [47] := branch (takeCase (fun _ => quick 13435442105213 (by decide)) (takeCase (fun _ => quick 7022981244193459 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 1021900602952255 986969104228800 [47] := branch (takeCase (fun _ => quick 3438485499833653 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 14827129655 13971025200 [41, 47] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 18845281791505 18190275425280 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 772656553451705 746234394232320 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 459641019305 433101795840 [41, 47] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 584203735536655 563898538798560 [47] := branch (takeCase (fun _ => quick 92296840215109 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 14248871598455 13426155685680 [41, 47] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 441715019552105 416210826270720 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 13693165606115255 12902535614406960 [41, 47] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [31, 41, 47] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_49 : safe 18222473165 17991880704 1 49 48 :=
  scan_sound 18222473165 17991880704 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(1726590487,0),(3,0),(1489550238563,0),(5,0),(3,0),(42772408001,0),(7,0),(3,0),(5,0),(947371054009,0),(3,0),(1570385008805,0),(13,0),(3,0),(979898563979,0),(276576675805,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(2115567908147,0),(7,0),(3,0),(545479839761,0),(113851227499,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_145 : safe 18222473165 17991880704 1 145 7 :=
  scan_sound 18222473165 17991880704 1 145 [(5,0),(3,0),(121183314293,0),(19,0),(3,0),(5,0),(1487204416429,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 18222473165 17991880704 1 := block (n:=55) (join z_2_2_1_1_11_49 z_2_2_1_1_11_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_49 : safe 18222473165 17991880704 2 49 48 :=
  scan_sound 18222473165 17991880704 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(19,0),(5,0),(3,0),(129241820052649,0),(7,0),(3,0),(5,0),(163717889237593,0),(3,0),(38998253454145,0),(92804619728425,0),(3,0),(13,0),(115156846305073,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(138959203494289,0),(7,0),(3,0),(25033182888265,0),(13,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_145 : safe 18222473165 17991880704 2 145 7 :=
  scan_sound 18222473165 17991880704 2 145 [(5,0),(3,0),(31,0),(381291060178825,0),(3,0),(5,0),(208055548314193,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 18222473165 17991880704 2 := block (n:=55) (join z_2_2_1_1_12_49 z_2_2_1_1_12_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_49 : safe 18222473165 17991880704 3 49 48 :=
  scan_sound 18222473165 17991880704 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(601951793685713,0),(7,0),(3,0),(5,0),(203368449234169,0),(3,0),(783521919198125,0),(65,0),(3,0),(1481291767186019,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(15450350442977627,0),(7,0),(3,0),(9288726739110593,0),(6078318011355907,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_145 : safe 18222473165 17991880704 3 145 7 :=
  scan_sound 18222473165 17991880704 3 145 [(5,0),(3,0),(7780932032037533,0),(247,0),(3,0),(5,0),(9086869123409989,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 18222473165 17991880704 3 := block (n:=55) (join z_2_2_1_1_13_49 z_2_2_1_1_13_145) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_49 : safe 18222473165 17991880704 4 49 32 :=
  scan_sound 18222473165 17991880704 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(567675627282495625,0),(5,0),(3,0),(296815133971827001,0),(7,0),(3,0),(5,0),(31,0),(3,0),(155,0),(888262319915908153,0),(3,0),(2184533409207837673,0),(31,0),(3,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 18222473165 17991880704 4 := block (n:=32) z_2_2_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_15_49 : safe 18222473165 17991880704 5 49 2 :=
  scan_sound 18222473165 17991880704 5 49 [(7,0),(3,0)] (by decide)
private lemma b_2_2_1_1_15 : barrier 18222473165 17991880704 5 := block (n:=2) z_2_2_1_1_15_49 (by decide)
private lemma b_2_2_1_1_16 : barrier 18222473165 17991880704 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 18222473165 17991880704 [] := by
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

private lemma row_2_2_1_1 : certified 387712195 374830848 [47] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 529579358519 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (takeCase (fun _ => quick 84789665341310425 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_2 : certified 15896199995 15376989312 [47] := branch (takeCase (fun _ => quick 189577289585 (by decide)) (takeCase (fun _ => quick 17850501920863 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 651744199795 630465486336 [47] := branch (takeCase (fun _ => quick 2115566689801 (by decide)) (takeCase (fun _ => quick 821058631018823 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 26721512191595 25849093864320 [47] := branch (takeCase (fun _ => quick 113009484681953 (by decide)) (takeCase (fun _ => quick 644671942541167 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 1095581999855395 1059812857361664 [47] := branch (takeCase (fun _ => quick 36454081987447801 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 9456395 8924544 [41, 47] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 12019078045 11631469752 [47] := branch (takeCase (fun _ => quick 84819374791 (by decide)) (takeCase (fun _ => quick 3275692185617 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 492782199845 477167199588 [47] := branch (takeCase (fun _ => quick 11622190741871 (by decide)) (takeCase (fun _ => quick 484358785870129 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 20204070193645 19564132122864 [47] := branch (takeCase (fun _ => quick 746041108798423 (by decide)) (takeCase (fun _ => quick 25486291948398377 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 828366877939445 802129693977180 [47] := branch (takeCase (fun _ => quick 2920674017749439 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 293148245 276939756 [41, 47] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 372591419395 360587275776 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 15276248195195 14792663718144 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 626326176002995 606507797855232 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 9087595595 8585411328 [41, 47] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 11550334001245 11178217262520 [47] := branch (takeCase (fun _ => quick 2016131969287 (by decide)) (takeCase (fun _ => quick 825708833628377 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 473563694051045 458573055793380 [47] := branch (takeCase (fun _ => quick 1680380604008111 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 281715463445 266148030060 [41, 47] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 358060354038595 346524746851584 [47] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 8733179366795 8250589210752 [41, 47] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 270728560370645 255768265812204 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 8392585371489995 7928816240457216 [41, 47] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [31, 41, 47] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (capEnd (by decide)))))))))

private lemma row_2_3_1_1 : certified 7366531705 7122769920 [47] := branch (takeCase (fun _ => quick 26127744931 (by decide)) (takeCase (fun _ => quick 1982807623373 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 302027799905 292203156480 [47] := branch (takeCase (fun _ => quick 2456429349611 (by decide)) (takeCase (fun _ => quick 51471316070917 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 12383139796105 11980499005440 [47] := branch (takeCase (fun _ => quick 77625418040563 (by decide)) (takeCase (fun _ => quick 197520018166397 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 507708731640305 491200628812800 [47] := branch (takeCase (fun _ => quick 4223971509850043 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 179671505 169589760 [41, 47] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 228362482855 221028454080 [47] := branch (takeCase (fun _ => quick 1012184252413 (by decide)) (takeCase (fun _ => quick 86631770703059 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 9362861797055 9067429199520 [47] := branch (takeCase (fun _ => quick 5686712488373 (by decide)) (takeCase (fun _ => quick 944908531667611 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 383877333679255 371769859762560 [47] := branch (takeCase (fun _ => quick 3527437380540589 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 5569816655 5262582240 [41, 47] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 7079236968505 6852104663040 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 290248715708705 281099436533760 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 172664316305 163145349120 [41, 47] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 219456346023655 212415467140800 [47] := branch (takeCase (fun _ => quick 243886677987133 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 5352593805455 5057511122400 [41, 47] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 165930407969105 156782850094080 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 5143842647042255 4860268358216160 [41, 47] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [31, 41, 47] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (capEnd (by decide))))))))

private lemma row_2_4_1_1 : certified 139964102395 135333612288 [47] := branch (takeCase (fun _ => quick 2078272951345 (by decide)) (takeCase (fun _ => quick 169185318986399 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 5738528198195 5551900332672 [47] := branch (takeCase (fun _ => quick 236570461660361 (by decide)) (takeCase (fun _ => quick 9654118066722823 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 235279656125995 227631135868416 [47] := branch (takeCase (fun _ => quick 2986776220861345 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 3413758595 3222228864 [41, 47] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 4338887174245 4199571156312 [47] := branch (takeCase (fun _ => quick 81542241260719 (by decide)) (takeCase (fun _ => quick 2884427806089329 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 177894374144045 172282407198228 [47] := branch (takeCase (fun _ => quick 4637378901985943 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 105826516445 99989789436 [41, 47] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 134505502401595 130190935021056 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 3280622009795 3099784167168 [41, 47] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 101699282303645 96093409876860 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_5 : certified 3152677751412995 2978895806877312 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 97733010293802845 92345770113891324 [41, 47] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [31, 41, 47] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2659317945505 2571339617280 [47] := branch (takeCase (fun _ => quick 16341096352555 (by decide)) (takeCase (fun _ => quick 365554501649861 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 109032035765705 105486146680320 [47] := branch (takeCase (fun _ => quick 162885724646195 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 64861413305 61222371840 [41, 47] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 82438856310655 79791882498720 [47] := branch (takeCase (fun _ => quick 521223404639605 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 2010703812455 1899806726160 [41, 47] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 2555604545630305 2473628711823360 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 62331818186105 58895921710080 [41, 47] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 1932286363769255 1825775486211600 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 59900877276846905 56599041985758720 [41, 47] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [31, 41, 47] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 50527040964595 48855453712128 [47] := branch (takeCase (fun _ => quick 2287819056663433 (by decide)) (takeCase (fun _ => quick 63780096629807303 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2 : certified 2071608679548395 2004236827285632 [47] := branch (takeCase (fun _ => quick 61903059846992993 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 1232366852795 1163225088384 [41, 47] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 1566338269902445 1516045798004472 [47] := branch (takeCase (fun _ => quick 12669051778193239 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 38203372436645 36096328523916 [41, 47] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 1184304545535995 1119022535025408 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 36713440911615845 34689734936571660 [41, 47] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [31, 41, 47] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 960013778327305 928253621514240 [47] := branch (takeCase (fun _ => quick 7339373523796339 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 23414970203105 22101276702720 [41, 47] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 725864076296255 685830242681280 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 22501786365183905 21261428188016640 [41, 47] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [31, 41, 47] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 444884433858995 419924257375104 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 13791417449628845 13030774611671196 [41, 47] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [31, 41, 47] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 8452804243320905 7978560890150400 [41, 47] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [31, 41, 47] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 31, 41, 47] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_49 : safe 12468007955 12283084800 1 49 43 :=
  scan_sound 12468007955 12283084800 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(99174065773,0),(3,0),(139674312641,0),(120838699087,0),(3,0),(7,0),(9851406409,0),(3,0),(129070121597,0),(5,0),(3,0),(171046840799,0),(7,0),(3,0),(5,0),(155825543143,0),(3,0),(192316671611,0),(65,0),(3,0),(80283205973,0),(91431270979,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(225560030713,0),(3,0),(300509926061,0),(7,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 12468007955 12283084800 1 := block (n:=43) z_3_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_49 : safe 12468007955 12283084800 2 49 43 :=
  scan_sound 12468007955 12283084800 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(5129203641271,0),(4573957923799,0),(3,0),(7,0),(14626106863591,0),(3,0),(95,0),(5,0),(3,0),(1515501548791,0),(7,0),(3,0),(5,0),(18387307666759,0),(3,0),(11114350136671,0),(180279376759,0),(3,0),(65,0),(25190267918191,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(20490116257159,0),(3,0),(19102640855311,0),(7,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 12468007955 12283084800 2 := block (n:=43) z_3_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_49 : safe 12468007955 12283084800 3 49 43 :=
  scan_sound 12468007955 12283084800 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(267853490413841,0),(2665,0),(3,0),(7,0),(1206391002454249,0),(3,0),(65,0),(5,0),(3,0),(168398108947919,0),(7,0),(3,0),(5,0),(763041482186407,0),(3,0),(838387699327091,0),(65,0),(3,0),(1520594541380477,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2228869626439417,0),(3,0),(4207101484304261,0),(7,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 12468007955 12283084800 3 := block (n:=43) z_3_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_49 : safe 12468007955 12283084800 4 49 37 :=
  scan_sound 12468007955 12283084800 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(24237612114630631,0),(34210623007455271,0),(3,0),(7,0),(18453258330164551,0),(3,0),(31005104557008151,0),(5,0),(3,0),(541431692272231,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(40570148644962151,0),(3,0),(59028595971351991,0),(155,0),(3,0),(164923982870005831,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 12468007955 12283084800 4 := block (n:=37) z_3_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_15_49 : safe 12468007955 12283084800 5 49 3 :=
  scan_sound 12468007955 12283084800 5 49 [(7,0),(3,0),(0,0)] (by decide)
private lemma b_3_1_1_1_15 : barrier 12468007955 12283084800 5 := block (n:=3) z_3_1_1_1_15_49 (by decide)
private lemma b_3_1_1_1_16 : barrier 12468007955 12283084800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 12468007955 12283084800 [] := by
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

private lemma row_3_1_1_1 : certified 265276765 255897600 [47] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 85952731433 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 523931306142151 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 10876347365 10497894400 [47] := branch (takeCase (fun _ => quick 89711718191 (by decide)) (takeCase (fun _ => quick 324886532353 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 445930241965 430419763200 [47] := branch (takeCase (fun _ => quick 800735543191 (by decide)) (takeCase (fun _ => quick 174001863079193 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 18283139920565 17647216384000 [47] := branch (takeCase (fun _ => quick 51128316115391 (by decide)) (takeCase (fun _ => quick 888029422519153 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 749608736743165 723535877836800 [47] := branch (takeCase (fun _ => quick 6699009762232231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 6470165 6092800 [41, 47] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 8223579715 7940822400 [47] := branch (takeCase (fun _ => quick 22259780761 (by decide)) (takeCase (fun _ => quick 818344528823 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 337166768315 325762785600 [47] := branch (takeCase (fun _ => quick 345667110641 (by decide)) (takeCase (fun _ => quick 87873202131103 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 13823837500915 13356463276800 [47] := branch (takeCase (fun _ => quick 41621040714121 (by decide)) (takeCase (fun _ => quick 4567545602416583 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 566777337537515 547615183416000 [47] := branch (takeCase (fun _ => quick 1772291295384161 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 200575115 189067200 [41, 47] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 254930971165 246173491200 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 10452169817765 10098974412800 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 428538962528365 414063812198400 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 6217828565 5861273600 [41, 47] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 7902860106115 7631386224000 [47] := branch (takeCase (fun _ => quick 47616754159321 (by decide)) (takeCase (fun _ => quick 876609151185143 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 324017264350715 313068534856000 [47] := branch (takeCase (fun _ => quick 2610361583448881 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 192752685515 181699672000 [41, 47] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 244988663289565 236572980940800 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 5975333250965 5632690022400 [41, 47] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 185235330779915 174613390884800 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_7 : certified 5742295254177365 5413015117619200 [41, 47] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [31, 41, 47] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (capEnd (by decide)))))))))

private lemma row_3_2_1_1 : certified 5040258535 4874849280 [47] := branch (takeCase (fun _ => quick 14546013757 (by decide)) (takeCase (fun _ => quick 63495833939 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 206650599935 199984888320 [47] := branch (takeCase (fun _ => quick 419775262709 (by decide)) (takeCase (fun _ => quick 82134640526107 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 8472674597335 8199496488960 [47] := branch (takeCase (fun _ => quick 51833874471661 (by decide)) (takeCase (fun _ => quick 2550797341715363 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 347379658490735 336179472115200 [47] := branch (takeCase (fun _ => quick 2082461854903589 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 122933135 116067840 [41, 47] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 156248014585 151272666720 [47] := branch (takeCase (fun _ => quick 768305163811 (by decide)) (takeCase (fun _ => quick 32727934597997 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 6406168597985 6205781065680 [47] := branch (takeCase (fun _ => quick 4668028135019 (by decide)) (takeCase (fun _ => quick 417523921046293 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 262652912517385 254440625423040 [47] := branch (takeCase (fun _ => quick 1413307956001651 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 3810927185 3601730160 [41, 47] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 4843688452135 4689605007360 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 198591226537535 192385462563840 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 118138742735 111657262080 [41, 47] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 150154342016185 145377907567200 [47] := branch (takeCase (fun _ => quick 167729673224419 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 3662301024785 3461378751600 [41, 47] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 113531331768335 107302744926720 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_6 : certified 3519471284818385 3326385096355440 [41, 47] := branch (capEnd (by decide))

private lemma row_3_2_7 : certified 109103609829369935 103117937990645760 [41, 47] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [31, 41, 47] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 95764912165 92634931200 [47] := branch (takeCase (fun _ => quick 676684341871 (by decide)) (takeCase (fun _ => quick 40935385657793 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 3926361398765 3800237772800 [47] := branch (takeCase (fun _ => quick 12000301449431 (by decide)) (takeCase (fun _ => quick 578522144786393 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 160980817349365 155811954278400 [47] := branch (takeCase (fun _ => quick 1307177262094591 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 2335729565 2205593600 [41, 47] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 2968712277115 2874577708800 [47] := branch (takeCase (fun _ => quick 4912056427441 (by decide)) (takeCase (fun _ => quick 508880301805343 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 121717203361715 117926128387200 [47] := branch (takeCase (fun _ => quick 760226260922441 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 72407616515 68442326400 [41, 47] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 92030080590565 89114803814400 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 2244636111965 2121781043200 [41, 47] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_4_1 : certified 2852932498307515 2762561813088000 [47] := branch (takeCase (fun _ => quick 5402595264203761 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 69583719470915 65775281264000 [41, 47] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 2157095303598365 2039033788108800 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 66869954411549315 63210047500297600 [41, 47] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [31, 41, 47] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1819533331135 1760076487680 [47] := branch (takeCase (fun _ => quick 4496003872693 (by decide)) (takeCase (fun _ => quick 348763067022683 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 74600866576535 72205042577920 [47] := branch (takeCase (fun _ => quick 50784992429 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 44378861735 41906583040 [41, 47] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 56405533265185 54617373508320 [47] := branch (takeCase (fun _ => quick 209122888131499 (by decide)) (takeCase (fun _ => quick 16708533971194181 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 2312626863872585 2240612727496080 [47] := branch (takeCase (fun _ => quick 13030449709126067 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 1375744713785 1300413654960 [41, 47] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 1748571531220735 1693193581148160 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 42648086127335 40314132884480 [41, 47] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 1322090669947385 1249739428999600 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 40984810768368935 38741923608568320 [41, 47] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [31, 41, 47] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 34571133291565 33441466060800 [47] := branch (takeCase (fun _ => quick 120095050838551 (by decide)) (takeCase (fun _ => quick 11936177953671833 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 1417416464954165 1371896333875200 [47] := branch (takeCase (fun _ => quick 1905480568629311 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 843198372965 796225382400 [41, 47] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 1071705132038515 1037730493699200 [47] := branch (takeCase (fun _ => quick 9933724064319241 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 26139149561915 24707868897600 [41, 47] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 810313636419365 765968817868800 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 25119722729000315 23745058235976000 [41, 47] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [31, 41, 47] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 656851532539735 635387867950080 [47] := branch (takeCase (fun _ => quick 2371216253628013 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 16020769086335 15128282570240 [41, 47] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 496643841676385 469449518507760 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 15395959091967935 14553407832570880 [41, 47] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [31, 41, 47] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 304394612640365 287437369139200 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 9436232991851315 8919540861100800 [41, 47] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [31, 41, 47] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 5783497640166935 5461310013949440 [41, 47] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [31, 41, 47] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 109886455163171765 103764890265344000 [41, 47] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [31, 41, 47] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 31, 41, 47] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 3448597945 3326776320 [47] := branch (takeCase (fun _ => quick 6480236515 (by decide)) (takeCase (fun _ => quick 248754242189 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 141392515745 136477038080 [47] := branch (takeCase (fun _ => quick 1089615864107 (by decide)) (takeCase (fun _ => quick 7254724074437 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 5797093145545 5595637770240 [47] := branch (takeCase (fun _ => quick 26759929196851 (by decide)) (takeCase (fun _ => quick 1717906308719165 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 237680818967345 229421227788800 [47] := branch (takeCase (fun _ => quick 744855947264507 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 84112145 79208960 [41, 47] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 106906536295 103234027680 [47] := branch (takeCase (fun _ => quick 800245087165 (by decide)) (takeCase (fun _ => quick 43887534611603 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 4383167988095 4235053087920 [47] := branch (takeCase (fun _ => quick 32879448734069 (by decide)) (takeCase (fun _ => quick 133319799649675 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 179709887511895 173639634557760 [47] := branch (takeCase (fun _ => quick 1224899960540269 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 2607476495 2457953040 [41, 47] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 3314102625145 3200358819840 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 135878207630945 131290910632960 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 80831771345 76199019520 [41, 47] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 102737181379495 99211227376800 [47] := branch (takeCase (fun _ => quick 542865105145597 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 2505784911695 2362172080400 [41, 47] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_5 : certified 77679332262545 73227336967680 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 2408059300138895 2270047448473360 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 74649838304305745 70371470905149440 [41, 47] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [31, 41, 47] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 65523360955 63375088896 [47] := branch (takeCase (fun _ => quick 966857132785 (by decide)) (takeCase (fun _ => quick 108373095754463 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2686457799155 2599887575424 [47] := branch (takeCase (fun _ => quick 46068785841545 (by decide)) (takeCase (fun _ => quick 5585428065429703 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 110144769765355 106596899523072 [47] := branch (takeCase (fun _ => quick 4951250687430241 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1598130755 1508930688 [41, 47] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 2031224189605 1966608227304 [47] := branch (takeCase (fun _ => quick 80408178700399 (by decide)) (takeCase (fun _ => quick 1990160943758321 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 83280191773805 80677761324876 [47] := branch (takeCase (fun _ => quick 14569395084119 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 49542053405 46824005412 [41, 47] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 62967949877755 60966835517952 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 2581685944987955 2501091847557888 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 1535803655555 1451591321856 [41, 47] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 1952006446210405 1889973881528040 [47] := branch (takeCase (fun _ => quick 10257144957316399 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 47609913322205 44999378131620 [41, 47] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 1475907312988355 1394980769234304 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 45753126702639005 43244403893417508 [41, 47] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [31, 41, 47] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 1244943858145 1204293027840 [47] := branch (takeCase (fun _ => quick 9695877124459 (by decide)) (takeCase (fun _ => quick 26490631171973 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2 : certified 51042698183945 49404687784960 [47] := branch (takeCase (fun _ => quick 404046427400051 (by decide)) (takeCase (fun _ => quick 5224049900877821 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3 : certified 2092750625541745 2025620872826880 [47] := branch (takeCase (fun _ => quick 2541491899493947 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 30364484345 28673643520 [41, 47] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 38593259602495 37370718020160 [47] := branch (takeCase (fun _ => quick 179686389502261 (by decide)) (takeCase (fun _ => quick 16254042528823835 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 1582323643702295 1533089217827040 [47] := branch (takeCase (fun _ => quick 4498660666675757 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 941299014695 889779000480 [41, 47] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 1196391047677345 1158529892782080 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 29180269455545 27584045066240 [41, 47] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 904588353121895 855106293104800 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 28042238946778745 26508295982300160 [41, 47] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [31, 41, 47] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 23653933304755 22881733867776 [47] := branch (takeCase (fun _ => quick 590437258650697 (by decide)) (takeCase (fun _ => quick 18026816039023367 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 969811265494955 938695891766144 [47] := branch (takeCase (fun _ => quick 14281759930023713 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 576925202555 544803187328 [41, 47] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 733271932447405 710048804084424 [47] := branch (takeCase (fun _ => quick 15169706665439383 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 17884681279205 16905923906772 [41, 47] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 554425119655355 524100666209536 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 17187178709316005 16247137677595220 [41, 47] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [31, 41, 47] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 449424732790345 434753109826560 [47] := branch (takeCase (fun _ => quick 3633720584228275 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 10961578848545 10351264519680 [41, 47] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 339808944304895 321212677126320 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 10534077273451745 9957916467932160 [41, 47] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [31, 41, 47] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 208269998122355 196674029834368 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 6456369941793005 6103040988297732 [41, 47] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [31, 41, 47] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 3957129964324745 3736806570813440 [41, 47] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 122671028894067095 115957778900554560 [41, 47] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [31, 41, 47] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 75185469322170155 70999324849415808 [41, 47] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [31, 41, 47] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 31, 41, 47] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 44831773285 43248199680 [47] := branch (takeCase (fun _ => quick 263230170031 (by decide)) (takeCase (fun _ => quick 10331430376577 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1838102704685 1774205905920 [47] := branch (takeCase (fun _ => quick 13225722224663 (by decide)) (takeCase (fun _ => quick 499633538019481 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 75362210892085 72743471861760 [47] := branch (takeCase (fun _ => quick 672831782233663 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 1093457885 1029719040 [41, 47] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 1389784971835 1342045696320 [47] := branch (takeCase (fun _ => quick 3974490716785 (by decide)) (takeCase (fun _ => quick 299149453099871 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 56981183845235 55055827018080 [47] := branch (takeCase (fun _ => quick 387930375788297 (by decide)) (takeCase (fun _ => quick 22707888457394599 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 2336228537654635 2257320861210240 [47] := branch (takeCase (fun _ => quick 17010590119812577 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 33897194435 31953468960 [41, 47] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 43083334126885 41604768092160 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 1766416699202285 1706786081495040 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 1050813027485 990589716480 [41, 47] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 1335583357933435 1289749162363200 [47] := branch (takeCase (fun _ => quick 3336978599905969 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 32575203852035 30708313389600 [41, 47] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 1009831319413085 951957747256320 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 31304770901805635 29510690197124640 [41, 47] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [31, 41, 47] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 851803692415 823878203904 [47] := branch (takeCase (fun _ => quick 3870683142517 (by decide)) (takeCase (fun _ => quick 1253306279039387 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 34923951389015 33798622507776 [47] := branch (takeCase (fun _ => quick 34312623597677 (by decide)) (takeCase (fun _ => quick 51335084688110371 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 1431882006949615 1385763138966528 [47] := branch (takeCase (fun _ => quick 20921211551710885 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 20775699815 19616147712 [41, 47] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 26405914464865 25565970514896 [47] := branch (takeCase (fun _ => quick 738984149350891 (by decide)) (takeCase (fun _ => quick 46574619115549877 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 1082642493059465 1048813504694424 [47] := branch (takeCase (fun _ => quick 23199500097832307 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 644046694265 608713583688 [41, 47] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 818583348410815 792570832155648 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 19965447522215 18870734098944 [41, 47] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 618928873188665 584993370071880 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 19186795068848615 18134795085232896 [41, 47] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [31, 41, 47] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 16184270155885 15655848284160 [47] := branch (takeCase (fun _ => quick 63759453438295 (by decide)) (takeCase (fun _ => quick 6648296800522073 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 663555076391285 642262537943040 [47] := branch (takeCase (fun _ => quick 1580886535529855 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 394738296485 372758292480 [41, 47] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 501712374832435 485820542067840 [47] := branch (takeCase (fun _ => quick 3228272563300297 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 12236887191035 11567155763520 [41, 47] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 379343502922085 358593477365760 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 11759648590584635 11116409447035200 [41, 47] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [31, 41, 47] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 307501132961815 297463279809024 [47] := branch (takeCase (fun _ => quick 10689831118604845 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 7500027633215 7082459043072 [41, 47] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 232500856629665 219777557180328 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 7207526555519615 6813325599435264 [41, 47] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [31, 41, 47] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 142500525031085 134566773304320 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 4417516275963635 4175775184099680 [41, 47] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 136943004554872685 129453235918755840 [41, 47] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [31, 41, 47] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2707509975590615 2556768744268032 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 83932809243309065 79339730095567368 [41, 47] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [31, 41, 47] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 51442689536221685 48578606192578560 [41, 47] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [31, 41, 47] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 31, 41, 47] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 582813052705 562226703360 [47] := branch (takeCase (fun _ => quick 2127094630315 (by decide)) (takeCase (fun _ => quick 201674107881797 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 23895335160905 23064681187840 [47] := branch (takeCase (fun _ => quick 145194915632051 (by decide)) (takeCase (fun _ => quick 1901557884232125 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 979708741597105 945665315051520 [47] := branch (takeCase (fun _ => quick 4323752448139387 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 14214952505 13386350080 [41, 47] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 18067204633855 17446597388640 [47] := branch (takeCase (fun _ => quick 110861735573749 (by decide)) (takeCase (fun _ => quick 5819351293063739 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 740755389988055 715725888110160 [47] := branch (takeCase (fun _ => quick 6107821555850477 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 440663527655 415395175920 [41, 47] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 560083343649505 540862088632320 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 13660569357305 12877668776960 [41, 47] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 423477650076455 399208150409200 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 13127807152370105 12375453081008640 [41, 47] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [31, 41, 47] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 11073448001395 10710418699008 [47] := branch (takeCase (fun _ => quick 77734746467593 (by decide)) (takeCase (fun _ => quick 6505612656060743 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 454011368057195 439382176628352 [47] := branch (takeCase (fun _ => quick 8159428527800801 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 270084097595 255009969024 [41, 47] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 343276888043245 332357680253592 [47] := branch (takeCase (fun _ => quick 4010104401471319 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 8372607025445 7913278101276 [41, 47] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 259550817788795 245319590201088 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 8046075351452645 7604915265295260 [41, 47] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [31, 41, 47] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1 : certified 210395512026505 203526066616320 [47] := branch (takeCase (fun _ => quick 1068865824147955 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 5131597854305 4845858728960 [41, 47] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 159079533483455 150373053683040 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 4931465537987105 4661716097259520 [41, 47] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [31, 41, 47] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1 : certified 97500359231795 92071985167744 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 3022511136185645 2857108789736556 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 93697845221754995 88573249731369728 [41, 47] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [31, 41, 47] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1852506825404105 1749368387504640 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 57427711587527255 54285087774753360 [41, 47] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [31, 41, 47] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 35197629682677995 33238000031905664 [41, 47] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [31, 41, 47] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 31, 41, 47] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 7576569685165 7308947251200 [47] := branch (takeCase (fun _ => quick 65892644044951 (by decide)) (takeCase (fun _ => quick 1631110596748313 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 310639357091765 299840859852800 [47] := branch (takeCase (fun _ => quick 1614118794908351 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 184794382565 174022553600 [41, 47] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 234873660240115 226805769388800 [47] := branch (takeCase (fun _ => quick 106454896861321 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 5728625859515 5400137366400 [41, 47] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 177587401644965 167409696563200 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 5505209450993915 5189706031664000 [41, 47] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [31, 41, 47] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1 : certified 143954824018135 139235445135360 [47] := branch (takeCase (fun _ => quick 969910894851565 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 3511093268735 3315129646080 [41, 47] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 108843891330785 102872616829920 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 3374160631254335 3189154719528960 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 104598979568884385 98863899903199200 [41, 47] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [31, 41, 47] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1_1 : certified 2735141656344565 2645838904934400 [47] := branch (takeCase (fun _ => quick 19659460852838911 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1 : certified 66710772105965 62996164403200 [41, 47] := branch (takeCase row_7_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 2068033935284915 1954849726636800 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 64109051993832365 60602310155878400 [41, 47] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [31, 41, 47] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 1267504670013335 1196935824788480 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 39292644770413385 37142414812967520 [41, 47] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [31, 41, 47] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 24082588730253365 22741789372108800 [41, 47] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [31, 41, 47] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 31, 41, 47] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 98495405907145 95016314373120 [47] := branch (takeCase (fun _ => quick 351470476719667 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 2402326973345 2262293199360 [41, 47] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 74472136173695 70201785842640 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 2308636221384545 2176326057784320 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 71567722862920895 67466178487976400 [41, 47] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [31, 41, 47] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1871412712235755 1810060788807936 [47] := branch (takeCase (fun _ => quick 55335996502443361 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 45644212493555 43096685447808 [41, 47] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 1414970587300205 1337344020302292 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 43864088206306355 41459011400791296 [41, 47] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [31, 41, 47] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 867240037377545 818950138168320 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 26884441158703895 25413046475035680 [41, 47] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [31, 41, 47] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 16477560710173355 15560165739858048 [41, 47] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [31, 41, 47] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 31, 41, 47] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 1280440276792885 1235212086958080 [47] := branch (takeCase (fun _ => quick 5099725768245055 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 31230250653485 29409811594240 [41, 47] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 968137770258035 912623216033760 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 30012270877999085 28292238753658880 [41, 47] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [31, 41, 47] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 593374762416215 560256910870272 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 18394617634902665 17385472265443128 [41, 47] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [31, 41, 47] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 11274120485908085 10646351797114880 [41, 47] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [31, 41, 47] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_9_5 : certified 131288951464929635 120105075267814560 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 31, 41, 47] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (takeCase row_9_5 (capEnd (by decide)))))))

private lemma row_10_1_1 : certified 405993258495305 382327550727680 [41, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 12585791013354455 11864101808518320 [41, 47] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [31, 41, 47] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 7713871911410795 7283339841362304 [41, 47] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [31, 41, 47] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 31, 41, 47] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 5277912360438965 4970258159462400 [41, 47] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [31, 41, 47] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 100280334848340335 94683417937758720 [41, 47] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [31, 41, 47] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 31, 41, 47] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 68612860685706545 64613356073013760 [41, 47] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [31, 41, 47] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 31, 41, 47] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [31, 41, 47] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 31, 41, 47] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 31, 41, 47] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 31, 41, 47] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def start : Finset ℕ := {1,3,5,13,15,19,31,39,41}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 167 at hi
  have u : i ≤ 136 := by omega
  interval_cases i
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{1,31},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{1,3,31},by decide,by decide⟩
  · exact ⟨{5,31},by decide,by decide⟩
  · exact ⟨{1,5,31},by decide,by decide⟩
  · exact ⟨{1,3,15,19},by decide,by decide⟩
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
  · exact ⟨{19,31},by decide,by decide⟩
  · exact ⟨{1,19,31},by decide,by decide⟩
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
  · exact ⟨{1,3,19,39},by decide,by decide⟩
  · exact ⟨{3,19,41},by decide,by decide⟩
  · exact ⟨{1,3,19,41},by decide,by decide⟩
  · exact ⟨{5,19,41},by decide,by decide⟩
  · exact ⟨{1,5,19,41},by decide,by decide⟩
  · exact ⟨{13,15,39},by decide,by decide⟩
  · exact ⟨{1,13,15,39},by decide,by decide⟩
  · exact ⟨{13,15,41},by decide,by decide⟩
  · exact ⟨{31,39},by decide,by decide⟩
  · exact ⟨{1,31,39},by decide,by decide⟩
  · exact ⟨{31,41},by decide,by decide⟩
  · exact ⟨{1,31,41},by decide,by decide⟩
  · exact ⟨{1,3,31,39},by decide,by decide⟩
  · exact ⟨{3,31,41},by decide,by decide⟩
  · exact ⟨{1,3,31,41},by decide,by decide⟩
  · exact ⟨{5,31,41},by decide,by decide⟩
  · exact ⟨{1,5,31,41},by decide,by decide⟩
  · exact ⟨{1,3,5,31,39},by decide,by decide⟩
  · exact ⟨{39,41},by decide,by decide⟩
  · exact ⟨{1,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,13,19,41},by decide,by decide⟩
  · exact ⟨{3,39,41},by decide,by decide⟩
  · exact ⟨{1,3,39,41},by decide,by decide⟩
  · exact ⟨{5,39,41},by decide,by decide⟩
  · exact ⟨{1,5,39,41},by decide,by decide⟩
  · exact ⟨{15,31,41},by decide,by decide⟩
  · exact ⟨{1,15,31,41},by decide,by decide⟩
  · exact ⟨{19,31,39},by decide,by decide⟩
  · exact ⟨{1,19,31,39},by decide,by decide⟩
  · exact ⟨{19,31,41},by decide,by decide⟩
  · exact ⟨{1,19,31,41},by decide,by decide⟩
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
  · exact ⟨{1,3,19,39,41},by decide,by decide⟩
  · exact ⟨{5,19,39,41},by decide,by decide⟩
  · exact ⟨{1,5,19,39,41},by decide,by decide⟩
  · exact ⟨{15,19,31,41},by decide,by decide⟩
  · exact ⟨{1,15,19,31,41},by decide,by decide⟩
  · exact ⟨{13,15,39,41},by decide,by decide⟩
  · exact ⟨{1,13,15,39,41},by decide,by decide⟩
  · exact ⟨{1,3,15,19,31,41},by decide,by decide⟩
  · exact ⟨{31,39,41},by decide,by decide⟩
  · exact ⟨{1,31,39,41},by decide,by decide⟩
  · exact ⟨{1,13,19,39,41},by decide,by decide⟩
  · exact ⟨{3,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,31,39,41},by decide,by decide⟩
  · exact ⟨{5,31,39,41},by decide,by decide⟩
  · exact ⟨{1,5,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,15,19,39,41},by decide,by decide⟩
  · exact ⟨{3,5,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,13,19,39,41},by decide,by decide⟩
  · exact ⟨{3,5,15,19,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,19,39,41},by decide,by decide⟩
  · exact ⟨{13,31,39,41},by decide,by decide⟩
  · exact ⟨{1,13,31,39,41},by decide,by decide⟩
  · exact ⟨{15,31,39,41},by decide,by decide⟩
  · exact ⟨{1,15,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,13,31,39,41},by decide,by decide⟩
  · exact ⟨{3,15,31,39,41},by decide,by decide⟩
  · exact ⟨{19,31,39,41},by decide,by decide⟩
  · exact ⟨{1,19,31,39,41},by decide,by decide⟩
  · exact ⟨{1,5,15,31,39,41},by decide,by decide⟩
  · exact ⟨{3,19,31,39,41},by decide,by decide⟩
  · exact ⟨{1,3,19,31,39,41},by decide,by decide⟩
  · exact ⟨{5,19,31,39,41},by decide,by decide⟩
  · exact ⟨{1,5,19,31,39,41},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 31, 39, 41, 47, 57, 65, 93, 95, 123, 141, 155, 195, 205, 235, 247, 285, 403, 465, 533, 589, 611, 615, 705, 741, 779, 893, 1209, 1235, 1271, 1457, 1599, 1767, 1833, 1927, 2015, 2337, 2665, 2679, 2945, 3055, 3705, 3813, 3895, 4371, 4465, 5781, 6045, 6355, 7285, 7657, 7995, 8835, 9165, 9635, 10127, 11609, 11685, 13395, 16523, 18941, 19065, 21855, 22971, 24149, 25051, 27683, 28905, 30381, 34827, 36613, 38285, 49569, 50635, 56823, 58045, 59737, 72447, 75153, 82615, 83049, 94705, 109839, 114855, 120745, 125255, 138415, 151905, 174135, 179211, 183065, 247845, 284115, 298685, 313937, 359879, 362235, 375765, 415245, 475969, 549195, 776581, 896055, 941811, 1079637, 1135003, 1427907, 1569685, 1799395, 2329743, 2379845, 3405009, 3882905, 4709055, 5398185, 5675015, 7139535, 11648715, 14755039, 17025045, 44265117, 73775195]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 221325585 39 31 212195055 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*31^f*41^g*47^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*31^f*41^g*47^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 31 f*geomSum 41 g*geomSum 47 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 221325585 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 31)) (Nat.le_self_pow hg.ne' 41)) (Nat.le_self_pow hh.ne' 47))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 49^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 49^8 ≤ m := by
      rw [show 49^8=49^7*49 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 221325585*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*31^f*41^g*47^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*31^f*41^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*31^f) (41^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (31^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 41),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 221325585 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*31^(f-1)*41^(g-1)*47^(h-1)*m
  have en : 3*N*m = 221325585*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (44265117*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 221325585*M = 44265117*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (44265117*M) := (show Odd 44265117 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 31 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 47 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (41, 1, false), (47, 1, false)] 49 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*31^e4*41^e5*47^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := caseK
