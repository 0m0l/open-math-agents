import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1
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

private def limit (N D : ℕ) := max 75 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*75*(3000000*75) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*75+1) ≤ N*u*(3000000*75) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*75+1) ≤ N*u^2*(3000000*75))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 75 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*75^3*(3000000*75)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*75 ≤ q := by omega
  have pp : 75 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*75 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 75^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<75) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 75^3 ≤ p^a*q^(b-1) := by
      have l : 75^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 75^3=75*75^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 75 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*75+1) ≤ N*p^a*(3000000*75) := by
    have t : D*(u+1)*(3000000*75+1) ≤ N*u*(3000000*75) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*75+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*75 ≤ q-3000000*75 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    75 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 75 n)
    (cap : 10^21 ≤ 3*(N*(75+2*n)^a)*(75+2*n) ∨
      D*(75+2*n)^2 ≤ N*(74+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 75+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (74+2*n) (by omega)
      rw [show 74+2*n+1 = 75+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (74+2*n)^2*x) eq
      have pos : 0 < (74+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-37) (by omega)
  rw [show 75+2*(k-37)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*75^2≤N*74^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*75^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*75^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*75^2) :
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
private lemma z_1_1_1_1_11_75 : safe 85016165 83543040 1 75 20 :=
  scan_sound 85016165 83543040 1 75 [(3,0),(7,0),(322292623,37),(3,0),(778627643,34),(5,0),(3,0),(1048292873,29),(7,0),(3,0),(5,0),(743418049,25),(3,0),(519758861,23),(65,0),(3,0),(618973091,20),(1055222533,20),(3,0),(95,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 85016165 83543040 1 := block (n:=20) z_1_1_1_1_11_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_75 : safe 85016165 83543040 2 75 20 :=
  scan_sound 85016165 83543040 2 75 [(3,0),(7,0),(20343954625,0),(3,0),(95,0),(5,0),(3,0),(98999579953,0),(7,0),(3,0),(5,0),(61326360673,0),(3,0),(169429273225,0),(158327909041,0),(3,0),(65,0),(13774814713,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 85016165 83543040 2 := block (n:=20) z_1_1_1_1_12_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_75 : safe 85016165 83543040 3 75 20 :=
  scan_sound 85016165 83543040 3 75 [(3,0),(7,0),(1722777315823,0),(3,0),(65,0),(5,0),(3,0),(9522820137113,0),(7,0),(3,0),(5,0),(3165277897729,0),(3,0),(13290161338709,0),(65,0),(3,0),(1528092606779,0),(65,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 85016165 83543040 3 := block (n:=20) z_1_1_1_1_13_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_75 : safe 85016165 83543040 4 75 20 :=
  scan_sound 85016165 83543040 4 75 [(3,0),(7,0),(463540417419361,0),(3,0),(178791156064273,0),(5,0),(3,0),(842145533605441,0),(7,0),(3,0),(5,0),(454921631493025,0),(3,0),(426706778423857,0),(732925845849409,0),(3,0),(548470233831025,0),(1763600793211153,0),(3,0),(2509669701709153,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 85016165 83543040 4 := block (n:=20) z_1_1_1_1_14_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_75 : safe 85016165 83543040 5 75 20 :=
  scan_sound 85016165 83543040 5 75 [(3,0),(7,0),(27360540223202383,0),(3,0),(95,0),(5,0),(3,0),(67151993645356073,0),(7,0),(3,0),(5,0),(17006748120096577,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(203676396668808373,0),(3,0),(1235,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 85016165 83543040 5 := block (n:=20) z_1_1_1_1_15_75 (by decide)
private lemma b_1_1_1_1_16 : barrier 85016165 83543040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 85016165 83543040 [] := by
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
private lemma z_1_1_1_1_21_75 : safe 6206180045 6099770880 1 75 21 :=
  scan_sound 6206180045 6099770880 1 75 [(3,0),(7,0),(31921134871,0),(3,0),(73184050787,0),(5,0),(3,0),(4757848001,0),(7,0),(3,0),(5,0),(118261376185,0),(3,0),(97319754149,0),(65,0),(3,0),(79480606859,0),(126887567581,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 6206180045 6099770880 1 := block (n:=21) z_1_1_1_1_21_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_75 : safe 6206180045 6099770880 2 75 21 :=
  scan_sound 6206180045 6099770880 2 75 [(3,0),(7,0),(7461921769657,0),(3,0),(95,0),(5,0),(3,0),(9322600588201,0),(7,0),(3,0),(5,0),(10465684266841,0),(3,0),(11273158966849,0),(9763065942313,0),(3,0),(65,0),(2181557985841,0),(3,0),(65,0),(5,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 6206180045 6099770880 2 := block (n:=21) z_1_1_1_1_22_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_75 : safe 6206180045 6099770880 3 75 21 :=
  scan_sound 6206180045 6099770880 3 75 [(3,0),(7,0),(569656499259511,0),(3,0),(65,0),(5,0),(3,0),(230828828589521,0),(7,0),(3,0),(5,0),(329460180231673,0),(3,0),(221356719071405,0),(65,0),(3,0),(355518220500323,0),(65,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 6206180045 6099770880 3 := block (n:=21) z_1_1_1_1_23_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_75 : safe 6206180045 6099770880 4 75 21 :=
  scan_sound 6206180045 6099770880 4 75 [(3,0),(7,0),(40529872329638233,0),(3,0),(26394684254370697,0),(5,0),(3,0),(23229445587265081,0),(7,0),(3,0),(5,0),(3131575703044249,0),(3,0),(43812883675899049,0),(10011633082274617,0),(3,0),(161168563282557673,0),(88185577025097865,0),(3,0),(39393252653078617,0),(5,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 6206180045 6099770880 4 := block (n:=21) z_1_1_1_1_24_75 (by decide)
private lemma b_1_1_1_1_25 : barrier 6206180045 6099770880 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 6206180045 6099770880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 6206180045 6099770880 [] := by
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

private lemma row_1_1_1_1 : certified 1164605 1128960 [73] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 1448280392905 (by decide)) (takeCase (fun _ => quick 255818066361985 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_75 : safe 3485662765 3427253760 1 75 22 :=
  scan_sound 3485662765 3427253760 1 75 [(3,0),(7,0),(13003703543,0),(3,0),(45113486275,0),(5,0),(3,0),(58753996513,0),(7,0),(3,0),(5,0),(49583606489,0),(3,0),(7470130501,0),(65,0),(3,0),(49907931883,0),(54073329533,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 3485662765 3427253760 1 := block (n:=22) z_1_1_1_2_11_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_75 : safe 3485662765 3427253760 2 75 22 :=
  scan_sound 3485662765 3427253760 2 75 [(3,0),(7,0),(2770470215897,0),(3,0),(95,0),(5,0),(3,0),(4864872849353,0),(7,0),(3,0),(5,0),(1292303178617,0),(3,0),(2073616779617,0),(1897179640649,0),(3,0),(65,0),(1029326221649,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 3485662765 3427253760 2 := block (n:=22) z_1_1_1_2_12_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_75 : safe 3485662765 3427253760 3 75 22 :=
  scan_sound 3485662765 3427253760 3 75 [(3,0),(7,0),(250742803168343,0),(3,0),(65,0),(5,0),(3,0),(70298399181553,0),(7,0),(3,0),(5,0),(266072466602009,0),(3,0),(501014483436877,0),(65,0),(3,0),(571610200052419,0),(65,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 3485662765 3427253760 3 := block (n:=22) z_1_1_1_2_13_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_75 : safe 3485662765 3427253760 4 75 22 :=
  scan_sound 3485662765 3427253760 4 75 [(3,0),(7,0),(17183915125357433,0),(3,0),(19310894663419817,0),(5,0),(3,0),(21352959864122969,0),(7,0),(3,0),(5,0),(7401687411686585,0),(3,0),(41188815376634057,0),(34164685887096665,0),(3,0),(14413233245891849,0),(32863987494194345,0),(3,0),(39753369518418041,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 3485662765 3427253760 4 := block (n:=22) z_1_1_1_2_14_75 (by decide)
private lemma b_1_1_1_2_15 : barrier 3485662765 3427253760 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 3485662765 3427253760 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 3485662765 3427253760 [] := by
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

private lemma row_1_1_1_2 : certified 47748805 46314240 [73] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 4267205489 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 15450077517473 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 1957701005 1898910720 [73] := branch (takeCase (fun _ => quick 10782845329 (by decide)) (takeCase (fun _ => quick 1182367904521 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 10011075725708473 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 80265741205 77855366400 [73] := branch (takeCase (fun _ => quick 1098576873257 (by decide)) (takeCase (fun _ => quick 54746518367969 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 3290895389405 3192070049280 [73] := branch (takeCase (fun _ => quick 27382138190593 (by decide)) (takeCase (fun _ => quick 1965116076608761 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 134926710965605 130874872047360 [73] := branch (takeCase (fun _ => quick 68458476973337 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [41, 73] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_75 : safe 1955371795 1924970880 1 75 27 :=
  scan_sound 1955371795 1924970880 1 75 [(3,0),(7,0),(395,0),(3,0),(2306950525,0),(5,0),(3,0),(27301494751,0),(7,0),(3,0),(5,0),(19088368871,0),(3,0),(6904546939,0),(65,0),(3,0),(13188209749,0),(15651779651,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7158315257,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1955371795 1924970880 1 := block (n:=27) z_1_1_2_1_11_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_75 : safe 1955371795 1924970880 2 75 27 :=
  scan_sound 1955371795 1924970880 2 75 [(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(2673840415607,0),(7,0),(3,0),(5,0),(1373312252615,0),(3,0),(3070492211039,0),(18881964791,0),(3,0),(65,0),(4050123383279,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2762862483719,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1955371795 1924970880 2 := block (n:=27) z_1_1_2_1_12_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_75 : safe 1955371795 1924970880 3 75 27 :=
  scan_sound 1955371795 1924970880 3 75 [(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(154806989346511,0),(7,0),(3,0),(5,0),(354250398994343,0),(3,0),(86788594517875,0),(65,0),(3,0),(332640111707773,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(558015085785593,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1955371795 1924970880 3 := block (n:=27) z_1_1_2_1_13_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_75 : safe 1955371795 1924970880 4 75 27 :=
  scan_sound 1955371795 1924970880 4 75 [(3,0),(7,0),(395,0),(3,0),(8672426775567767,0),(5,0),(3,0),(4310261254113767,0),(7,0),(3,0),(5,0),(8575876473342215,0),(3,0),(19666416708601079,0),(14972773721349095,0),(3,0),(23930335303242551,0),(443224605779351,0),(3,0),(153930506015687,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5965766899522439,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1955371795 1924970880 4 := block (n:=27) z_1_1_2_1_14_75 (by decide)
private lemma b_1_1_2_1_15 : barrier 1955371795 1924970880 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_16 : barrier 1955371795 1924970880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1955371795 1924970880 [] := by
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

private lemma row_1_1_2_1 : certified 26785915 26013120 [73] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 5634435215 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 42320460044063 (by decide)) (takeCase (fun _ => quick 5955460749228071 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 1098222515 1067157280 [73] := branch (takeCase (fun _ => quick 3861948655 (by decide)) (takeCase (fun _ => quick 520331547607 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 2327067275030311 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 45027123115 43754067840 [73] := branch (takeCase (fun _ => quick 433024169111 (by decide)) (takeCase (fun _ => quick 3921141727583 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 1846112047715 1793917400800 [73] := branch (takeCase (fun _ => quick 2295922542079 (by decide)) (takeCase (fun _ => quick 391483887217063 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 75690593956315 73550614052160 [73] := branch (takeCase (fun _ => quick 368947067649575 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [41, 73] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_75 : safe 44973551285 44277811200 1 75 27 :=
  scan_sound 44973551285 44277811200 1 75 [(3,0),(7,0),(624448983967,0),(3,0),(729642441611,0),(5,0),(3,0),(678662050937,0),(7,0),(3,0),(5,0),(251121486769,0),(3,0),(525430861373,0),(65,0),(3,0),(184615811699,0),(702000420277,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(208815286639,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 44973551285 44277811200 1 := block (n:=27) z_1_1_3_1_11_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_75 : safe 44973551285 44277811200 2 75 27 :=
  scan_sound 44973551285 44277811200 2 75 [(3,0),(7,0),(45196717570993,0),(3,0),(95,0),(5,0),(3,0),(41154945614113,0),(7,0),(3,0),(5,0),(28462266148177,0),(3,0),(2725087397113,0),(48941893408417,0),(3,0),(65,0),(38172369995113,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(123305656098577,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 44973551285 44277811200 2 := block (n:=27) z_1_1_3_1_12_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_75 : safe 44973551285 44277811200 3 75 27 :=
  scan_sound 44973551285 44277811200 3 75 [(3,0),(7,0),(3385316749503487,0),(3,0),(65,0),(5,0),(3,0),(3124846860389897,0),(7,0),(3,0),(5,0),(4741465133069041,0),(3,0),(5891209313603333,0),(65,0),(3,0),(7005546756301451,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(17676172209756271,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 44973551285 44277811200 3 := block (n:=27) z_1_1_3_1_13_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_75 : safe 44973551285 44277811200 4 75 10 :=
  scan_sound 44973551285 44277811200 4 75 [(3,0),(7,0),(84402618211808593,0),(3,0),(42647599799250433,0),(5,0),(3,0),(440730222064821553,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 44973551285 44277811200 4 := block (n:=10) z_1_1_3_1_14_75 (by decide)
private lemma b_1_1_3_1_15 : barrier 44973551285 44277811200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 44973551285 44277811200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 44973551285 44277811200 [] := by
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

private lemma row_1_1_3_1 : certified 616076045 598348800 [73] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 222813680521 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 1823434688127289 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 25259117845 24546547200 [73] := branch (takeCase (fun _ => quick 306352056233 (by decide)) (takeCase (fun _ => quick 18464007107681 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1035623831645 1006422681600 [73] := branch (takeCase (fun _ => quick 3034495508353 (by decide)) (takeCase (fun _ => quick 359654315163001 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 42460577097445 41263344192000 [73] := branch (takeCase (fun _ => quick 18930497089433 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [41, 73] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 14169749035 13762069440 [73] := branch (takeCase (fun _ => quick 200470458647 (by decide)) (takeCase (fun _ => quick 8085530039327 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 580959710435 564572515360 [73] := branch (takeCase (fun _ => quick 2601378045759 (by decide)) (takeCase (fun _ => quick 431792853130759 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 23819348127835 23147800798080 [73] := branch (takeCase (fun _ => quick 290214416925479 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [41, 73] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 325904227805 316527644160 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 13362073340005 12985169783040 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 547845006940205 532399497477120 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [41, 73] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7495797239515 7280135862720 [73] := branch (takeCase (fun _ => quick 43867146607271 (by decide)) (takeCase (fun _ => quick 7044142339786991 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 307327686820115 298658906939680 [73] := branch (takeCase (fun _ => quick 1469281395374351 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [41, 73] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 172403336508845 167443124889600 [73] := branch (takeCase (fun _ => quick 1279651457137393 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [41, 73] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [41, 73] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [41, 73] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 41, 73] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_75 : safe 1615307135 1591494912 1 75 31 :=
  scan_sound 1615307135 1591494912 1 75 [(3,0),(7,0),(20809506325,0),(3,0),(36680319545,0),(5,0),(3,0),(26375188211,1),(7,0),(3,0),(5,0),(71354104411,0),(3,0),(69095464799,0),(13,0),(3,0),(75751591985,0),(8248911751,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(100944030377,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1615307135 1591494912 1 := block (n:=31) z_1_2_1_1_11_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_75 : safe 1615307135 1591494912 2 75 31 :=
  scan_sound 1615307135 1591494912 2 75 [(3,0),(7,0),(9152064248155,0),(3,0),(19,0),(5,0),(3,0),(10472136169771,0),(7,0),(3,0),(5,0),(4501155077179,0),(3,0),(2527725915763,0),(16082942810539,0),(3,0),(13,0),(2642220047683,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(9142876185187,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1615307135 1591494912 2 := block (n:=31) z_1_2_1_1_12_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_75 : safe 1615307135 1591494912 3 75 31 :=
  scan_sound 1615307135 1591494912 3 75 [(3,0),(7,0),(28524818768437,0),(3,0),(65,0),(5,0),(3,0),(68091252595235,0),(7,0),(3,0),(5,0),(58758849524251,0),(3,0),(1017384021052919,0),(65,0),(3,0),(234864456376121,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(3557009045823137,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1615307135 1591494912 3 := block (n:=31) z_1_2_1_1_13_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_75 : safe 1615307135 1591494912 4 75 31 :=
  scan_sound 1615307135 1591494912 4 75 [(3,0),(7,0),(16806581732752699,0),(3,0),(71781675969404875,0),(5,0),(3,0),(62989597666894555,0),(7,0),(3,0),(5,0),(41066703918510331,0),(3,0),(29691161895563563,0),(110555697592570075,0),(3,0),(157695207345273835,0),(173141263435875787,0),(3,0),(28703253842363707,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(18132147743461387,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1615307135 1591494912 4 := block (n:=31) z_1_2_1_1_14_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_75 : safe 1615307135 1591494912 5 75 1 :=
  scan_sound 1615307135 1591494912 5 75 [(3,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1615307135 1591494912 5 := block (n:=1) z_1_2_1_1_15_75 (by decide)
private lemma b_1_2_1_1_16 : barrier 1615307135 1591494912 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1615307135 1591494912 [] := by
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

private lemma row_1_2_1_1 : certified 22127495 21506688 [73] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 71646749731 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 251226011819827 (by decide)) (takeCase (fun _ => quick 37312030295949979 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 907227295 882286272 [73] := branch (takeCase (fun _ => quick 44065860995 (by decide)) (takeCase (fun _ => quick 2132497341803 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 21772121988189179 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 37196319095 36174249216 [73] := branch (takeCase (fun _ => quick 1165399330891 (by decide)) (takeCase (fun _ => quick 50281322504179 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1525049082895 1483144729920 [73] := branch (takeCase (fun _ => quick 5491632692051 (by decide)) (takeCase (fun _ => quick 756735034948091 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 62527012398695 60808934438784 [73] := branch (takeCase (fun _ => quick 3265534394980891 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [41, 73] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_2_1 : certified 508932385 495549936 [73] := branch (takeCase (fun _ => quick 24636589949 (by decide)) (takeCase (fun _ => quick 1709075127125 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 5625542540310869 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 20866227785 20329346184 [73] := branch (takeCase (fun _ => quick 525766987621 (by decide)) (takeCase (fun _ => quick 51571057220149 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 855515339185 833514992352 [73] := branch (takeCase (fun _ => quick 7921321129133 (by decide)) (takeCase (fun _ => quick 1250655032102597 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 35076128906585 34174126485240 [73] := branch (takeCase (fun _ => quick 161726359163125 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [41, 73] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 11705444855 11398544640 [73] := branch (takeCase (fun _ => quick 49859701195 (by decide)) (takeCase (fun _ => quick 8413808278387 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 479923239055 467611724160 [73] := branch (takeCase (fun _ => quick 3498917101523 (by decide)) (takeCase (fun _ => quick 307614737707451 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 19676852801255 19172352084480 [73] := branch (takeCase (fun _ => quick 29048278821019 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 806750964851455 786066706857600 [73] := branch (takeCase (fun _ => quick 3028770233463587 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [41, 73] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 269225231665 262167422832 [73] := branch (takeCase (fun _ => quick 6565786910765 (by decide)) (takeCase (fun _ => quick 299025448336997 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 11038234498265 10755106417608 [73] := branch (takeCase (fun _ => quick 460688429756053 (by decide)) (takeCase (fun _ => quick 46083543977038669 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 452567614428865 440965605203424 [73] := branch (takeCase (fun _ => quick 20331611881348829 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [41, 73] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6192180328295 6029851621248 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 253879393460095 247367484366912 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [41, 73] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 142420147550785 138686588184816 [73] := branch (takeCase (fun _ => quick 4418477528020349 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [41, 73] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [41, 73] := branch (capEnd (by decide))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [41, 73] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 41, 73] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_75 : safe 30690835565 30242580480 1 75 31 :=
  scan_sound 30690835565 30242580480 1 75 [(3,0),(7,0),(143385742903,0),(3,0),(57480508931,0),(5,0),(3,0),(487467516833,0),(7,0),(3,0),(5,0),(119022889369,0),(3,0),(474824625413,0),(65,0),(3,0),(153121805099,0),(118904339773,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(187492999303,0),(3,0),(49162386899,0),(7,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 30690835565 30242580480 1 := block (n:=31) z_1_3_1_1_11_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_75 : safe 30690835565 30242580480 2 75 31 :=
  scan_sound 30690835565 30242580480 2 75 [(3,0),(7,0),(17492668852633,0),(3,0),(95,0),(5,0),(3,0),(19605795513481,0),(7,0),(3,0),(5,0),(21347063901241,0),(3,0),(56788110456865,0),(61228122027529,0),(3,0),(65,0),(6914156326417,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(90349113771001,0),(3,0),(86806415873137,0),(7,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 30690835565 30242580480 2 := block (n:=31) z_1_3_1_1_12_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_75 : safe 30690835565 30242580480 3 75 31 :=
  scan_sound 30690835565 30242580480 3 75 [(3,0),(7,0),(1670552757472663,0),(3,0),(65,0),(5,0),(3,0),(1517024069210033,0),(7,0),(3,0),(5,0),(1501148554486489,0),(3,0),(4316117708422925,0),(65,0),(3,0),(846339392558339,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(426596811007879,0),(3,0),(1077715303032059,0),(7,0),(3,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 30690835565 30242580480 3 := block (n:=31) z_1_3_1_1_13_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_75 : safe 30690835565 30242580480 4 75 14 :=
  scan_sound 30690835565 30242580480 4 75 [(3,0),(7,0),(70675896281236537,0),(3,0),(37108364229956713,0),(5,0),(3,0),(266647466303033113,0),(7,0),(3,0),(5,0),(420160388766836089,0),(3,0),(571830298600183177,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 30690835565 30242580480 4 := block (n:=14) z_1_3_1_1_14_75 (by decide)
private lemma b_1_3_1_1_15 : barrier 30690835565 30242580480 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 30690835565 30242580480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 30690835565 30242580480 [] := by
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

private lemma row_1_3_1_1 : certified 420422405 408683520 [73] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 235160874289 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 490543882461793 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 17237318605 16765754880 [73] := branch (takeCase (fun _ => quick 196978250321 (by decide)) (takeCase (fun _ => quick 15211994022857 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 706730062805 687405680640 [73] := branch (takeCase (fun _ => quick 19180988905 (by decide)) (takeCase (fun _ => quick 57725390197921 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 28975932575005 28183642636800 [73] := branch (takeCase (fun _ => quick 135018482431937 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [41, 73] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 9669715315 9416749440 [73] := branch (takeCase (fun _ => quick 103958399087 (by decide)) (takeCase (fun _ => quick 8064251352695 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 396458327915 386310935360 [73] := branch (takeCase (fun _ => quick 3986336809815 (by decide)) (takeCase (fun _ => quick 330411843481567 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 16254791444515 15838972558080 [73] := branch (takeCase (fun _ => quick 219931300276223 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 666446449225115 649398099089600 [73] := branch (takeCase (fun _ => quick 2453415502512999 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [41, 73] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 222403452245 216602265600 [73] := branch (takeCase (fun _ => quick 1615408511593 (by decide)) (takeCase (fun _ => quick 210610566101281 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 9118541542045 8885850086400 [73] := branch (takeCase (fun _ => quick 128217677641793 (by decide)) (takeCase (fun _ => quick 7846160518022201 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 373860203223845 364325010739200 [73] := branch (takeCase (fun _ => quick 2350910311391833 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [41, 73] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5115279401635 4981869137280 [73] := branch (takeCase (fun _ => quick 25617797460095 (by decide)) (takeCase (fun _ => quick 617242817492999 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 209726455467035 204375250560320 [73] := branch (takeCase (fun _ => quick 1736829941856743 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [41, 73] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 117651426237605 114583007185920 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [41, 73] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [41, 73] := branch (capEnd (by decide))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [41, 73] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 41, 73] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 7988025695 7765043328 [73] := branch (takeCase (fun _ => quick 395408894275 (by decide)) (takeCase (fun _ => quick 5479665735979 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 327509053495 318551658432 [73] := branch (takeCase (fun _ => quick 8906471822987 (by decide)) (takeCase (fun _ => quick 1397180487312371 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 13427871193295 13060802877696 [73] := branch (takeCase (fun _ => quick 602577381152659 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 550542718925095 535493102867520 [73] := branch (takeCase (fun _ => quick 654530482927451 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [41, 73] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 183724590985 178919540016 [73] := branch (takeCase (fun _ => quick 11681215198805 (by decide)) (takeCase (fun _ => quick 461890075612781 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 7532708230385 7339961129704 [73] := branch (takeCase (fun _ => quick 112956007290093 (by decide)) (takeCase (fun _ => quick 19348679406338005 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 308841037445785 300942666306912 [73] := branch (takeCase (fun _ => quick 210044013600293 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [41, 73] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4225665592655 4115472963840 [73] := branch (takeCase (fun _ => quick 32108482368787 (by decide)) (takeCase (fun _ => quick 952354376394619 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 173252289298855 168832378968960 [73] := branch (takeCase (fun _ => quick 804166475139035 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [41, 73] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 97190308631065 94656201711792 [73] := branch (takeCase (fun _ => quick 2760898912613285 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [41, 73] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [41, 73] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 41, 73] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 151772488205 147535879680 [73] := branch (takeCase (fun _ => quick 1992350450449 (by decide)) (takeCase (fun _ => quick 57112360087177 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6222672016405 6052483825920 [73] := branch (takeCase (fun _ => quick 26015114362025 (by decide)) (takeCase (fun _ => quick 5081308759330913 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 255129552672605 248155349621760 [73] := branch (takeCase (fun _ => quick 461389992537217 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [41, 73] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3490767228715 3399472560960 [73] := branch (takeCase (fun _ => quick 27230446132247 (by decide)) (takeCase (fun _ => quick 664741721703071 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 143121456377315 139459314822240 [73] := branch (takeCase (fun _ => quick 11679080045695 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [41, 73] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 80287646260445 78194016230400 [73] := branch (takeCase (fun _ => quick 367249743282433 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [41, 73] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [41, 73] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 41, 73] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2883677275895 2803181770368 [73] := branch (takeCase (fun _ => quick 53261812693963 (by decide)) (takeCase (fun _ => quick 9492187889087731 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 118230768311695 114997195008192 [73] := branch (takeCase (fun _ => quick 7625455357625939 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [41, 73] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 66324577345585 64589979958896 [73] := branch (takeCase (fun _ => quick 3155935848473453 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [41, 73] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [41, 73] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 41, 73] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 54789868242005 53260453693440 [73] := branch (takeCase (fun _ => quick 767565173749609 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [41, 73] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [41, 73] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 41, 73] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [41, 73] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 41, 73] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [41, 73] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 41, 73] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [41, 73] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 41, 73] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 41, 73] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_75 : safe 1105210145 1092026880 1 75 47 :=
  scan_sound 1105210145 1092026880 1 75 [(3,0),(7,0),(0,0),(3,0),(4100807015,0),(5,0),(3,0),(7343374061,0),(7,0),(3,0),(5,0),(2153473669,0),(3,0),(7690504193,0),(65,0),(3,0),(22237379183,1),(1828230361,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(24802627867,0),(3,0),(677587703,0),(7,0),(3,0),(115,0),(25238262991,0),(3,0),(11,0),(5,0),(3,0),(560552081,0),(95,0),(3,0),(5,0),(28780011625,0),(3,0),(7,0),(205,0),(3,0),(7970381843,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1105210145 1092026880 1 := block (n:=47) z_2_1_1_1_11_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_75 : safe 1105210145 1092026880 2 75 47 :=
  scan_sound 1105210145 1092026880 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1571926368949,0),(7,0),(3,0),(5,0),(1318274269861,0),(3,0),(59380771693,0),(1655628847669,0),(3,0),(65,0),(2071740039325,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3227630008165,0),(3,0),(3389404858237,0),(7,0),(3,0),(365,0),(65,0),(3,0),(11,0),(5,0),(3,0),(4826564687629,0),(3110781846037,0),(3,0),(5,0),(1583186868541,0),(3,0),(7,0),(95,0),(3,0),(2561001159349,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1105210145 1092026880 2 := block (n:=47) z_2_1_1_1_12_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_75 : safe 1105210145 1092026880 3 75 47 :=
  scan_sound 1105210145 1092026880 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(17161858341821,0),(7,0),(3,0),(5,0),(179471309912773,0),(3,0),(171740167347305,0),(65,0),(3,0),(235231401057383,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(238884885523483,0),(3,0),(43218262322687,0),(7,0),(3,0),(115,0),(198128812558471,0),(3,0),(11,0),(5,0),(3,0),(10035821001881,0),(1235,0),(3,0),(5,0),(223118499808033,0),(3,0),(7,0),(205,0),(3,0),(367860237450563,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1105210145 1092026880 3 := block (n:=47) z_2_1_1_1_13_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_75 : safe 1105210145 1092026880 4 75 47 :=
  scan_sound 1105210145 1092026880 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11651780941810693,0),(7,0),(3,0),(5,0),(10907866726951141,0),(3,0),(6285281221594549,0),(17606528615142661,0),(3,0),(7233427185341173,0),(6936789779415061,0),(3,0),(4799252844142501,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12994141136184421,0),(3,0),(51535984881331669,0),(7,0),(3,0),(57603437203809349,0),(205,0),(3,0),(11,0),(5,0),(3,0),(105871918129721077,0),(58945962579871429,0),(3,0),(5,0),(75956285661011797,0),(3,0),(7,0),(123536426861770837,0),(3,0),(67225082265308677,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1105210145 1092026880 4 := block (n:=47) z_2_1_1_1_14_75 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_75 : safe 1105210145 1092026880 5 75 4 :=
  scan_sound 1105210145 1092026880 5 75 [(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 1105210145 1092026880 5 := block (n:=4) z_2_1_1_1_15_75 (by decide)
private lemma b_2_1_1_1_16 : barrier 1105210145 1092026880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1105210145 1092026880 [] := by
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

private lemma row_2_1_1_1 : certified 15139865 14757120 [73] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 4379952445 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 56728586032045 (by decide)) (takeCase (fun _ => quick 2069255944887109 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_75 : safe 45313615945 44799102720 1 75 48 :=
  scan_sound 45313615945 44799102720 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(734637575461,0),(7,0),(3,0),(5,0),(527551225085,0),(3,0),(324800363545,0),(65,0),(3,0),(707518294231,0),(955768506161,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(869266792355,0),(3,0),(1028486681119,0),(7,0),(3,0),(115,0),(222856354871,0),(3,0),(11,0),(5,0),(3,0),(76208230441,0),(95,0),(3,0),(5,0),(1165879666241,0),(3,0),(7,0),(205,0),(3,0),(50289135067,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_171 : safe 45313615945 44799102720 1 171 3 :=
  scan_sound 45313615945 44799102720 1 171 [(3,0),(173464582129,0),(5,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 45313615945 44799102720 1 := block (n:=51) (join z_2_1_1_2_11_75 z_2_1_1_2_11_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_75 : safe 45313615945 44799102720 2 75 48 :=
  scan_sound 45313615945 44799102720 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(16425263067053,0),(7,0),(3,0),(5,0),(83848206398237,0),(3,0),(13740661094309,0),(85924592304941,0),(3,0),(65,0),(5227494084437,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8268645759197,0),(3,0),(63842263498037,0),(7,0),(3,0),(365,0),(65,0),(3,0),(11,0),(5,0),(3,0),(132674407162949,0),(155023633318157,0),(3,0),(5,0),(74512271564021,0),(3,0),(7,0),(95,0),(3,0),(76175997926573,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_171 : safe 45313615945 44799102720 2 171 3 :=
  scan_sound 45313615945 44799102720 2 171 [(3,0),(163637675268821,0),(5,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 45313615945 44799102720 2 := block (n:=51) (join z_2_1_1_2_12_75 z_2_1_1_2_12_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_75 : safe 45313615945 44799102720 3 75 48 :=
  scan_sound 45313615945 44799102720 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(279301487137141,0),(7,0),(3,0),(5,0),(6334610605142333,0),(3,0),(8288321345283649,0),(65,0),(3,0),(6014627206056463,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2315721978872483,0),(3,0),(20224933245917671,0),(7,0),(3,0),(115,0),(12548610327892271,0),(3,0),(11,0),(5,0),(3,0),(27302683728883441,0),(1235,0),(3,0),(5,0),(7925822798905913,0),(3,0),(7,0),(205,0),(3,0),(36205710881382283,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_171 : safe 45313615945 44799102720 3 171 3 :=
  scan_sound 45313615945 44799102720 3 171 [(3,0),(14965,0),(5,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 45313615945 44799102720 3 := block (n:=51) (join z_2_1_1_2_13_75 z_2_1_1_2_13_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_75 : safe 45313615945 44799102720 4 75 10 :=
  scan_sound 45313615945 44799102720 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(184466728499843453,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 45313615945 44799102720 4 := block (n:=10) z_2_1_1_2_14_75 (by decide)
private lemma b_2_1_1_2_15 : barrier 45313615945 44799102720 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 45313615945 44799102720 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 45313615945 44799102720 [] := by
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

private lemma row_2_1_1_2 : certified 620734465 605393280 [73] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 384481506677 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 1900341472428005 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 25450113065 24821475840 [73] := branch (takeCase (fun _ => quick 291750918805 (by decide)) (takeCase (fun _ => quick 8851254629869 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1043454635665 1017680860800 [73] := branch (takeCase (fun _ => quick 5997749324429 (by decide)) (takeCase (fun _ => quick 768319684183973 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 42781640062265 41724915644160 [73] := branch (takeCase (fun _ => quick 589005228459973 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [41, 73] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_75 : safe 25419833335 25162119360 1 75 48 :=
  scan_sound 25419833335 25162119360 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(168181275175,0),(65,0),(3,0),(419778142825,0),(224352530447,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(244780791197,0),(3,0),(304149450529,0),(7,0),(3,0),(115,0),(158190921737,0),(3,0),(11,0),(5,0),(3,0),(211070436247,0),(95,0),(3,0),(5,0),(239869465343,0),(3,0),(7,0),(205,0),(3,0),(133355412325,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_171 : safe 25419833335 25162119360 1 171 13 :=
  scan_sound 25419833335 25162119360 1 171 [(3,0),(249334007119,0),(5,0),(3,0),(502943624977,0),(65,0),(3,0),(5,0),(11,0),(3,0),(253817892061,0),(771430769315,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 25419833335 25162119360 1 := block (n:=61) (join z_2_1_2_1_11_75 z_2_1_2_1_11_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_75 : safe 25419833335 25162119360 2 75 48 :=
  scan_sound 25419833335 25162119360 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(48227632256411,0),(39954157497299,0),(3,0),(65,0),(57383232677483,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(45365662329251,0),(3,0),(8802724978379,0),(7,0),(3,0),(365,0),(65,0),(3,0),(11,0),(5,0),(3,0),(35610138630587,0),(53889406866035,0),(3,0),(5,0),(15095882564363,0),(3,0),(7,0),(95,0),(3,0),(13965503571731,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_171 : safe 25419833335 25162119360 2 171 13 :=
  scan_sound 25419833335 25162119360 2 171 [(3,0),(132970937341931,0),(5,0),(3,0),(121340059658411,0),(139444848644603,0),(3,0),(5,0),(11,0),(3,0),(845,0),(69633734957219,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 25419833335 25162119360 2 := block (n:=61) (join z_2_1_2_1_12_75 z_2_1_2_1_12_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_75 : safe 25419833335 25162119360 3 75 48 :=
  scan_sound 25419833335 25162119360 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(387491325717631,0),(65,0),(3,0),(4697486949814321,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9149040023048861,0),(3,0),(10123194135110233,0),(7,0),(3,0),(115,0),(3163850228762897,0),(3,0),(11,0),(5,0),(3,0),(4468665038852047,0),(1235,0),(3,0),(5,0),(11214198760142471,0),(3,0),(7,0),(205,0),(3,0),(15773989281196981,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_171 : safe 25419833335 25162119360 3 171 13 :=
  scan_sound 25419833335 25162119360 3 171 [(3,0),(14965,0),(5,0),(3,0),(20528553530197417,0),(65,0),(3,0),(5,0),(11,0),(3,0),(3737252999637085,0),(26656482923084579,0),(3,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 25419833335 25162119360 3 := block (n:=61) (join z_2_1_2_1_13_75 z_2_1_2_1_13_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_75 : safe 25419833335 25162119360 4 75 16 :=
  scan_sound 25419833335 25162119360 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(408591131996615123,0),(426933739153385603,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 25419833335 25162119360 4 := block (n:=16) z_2_1_2_1_14_75 (by decide)
private lemma b_2_1_2_1_15 : barrier 25419833335 25162119360 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 25419833335 25162119360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 25419833335 25162119360 [] := by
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

private lemma row_2_1_2_1 : certified 348216895 340028640 [73] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 291879297707 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 1321801669488155 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 14276892695 13949270160 [73] := branch (takeCase (fun _ => quick 150512946187 (by decide)) (takeCase (fun _ => quick 4253531845699 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 585352600495 571928172480 [73] := branch (takeCase (fun _ => quick 6042810565811 (by decide)) (takeCase (fun _ => quick 453104733258587 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 23999456620295 23449063167600 [73] := branch (takeCase (fun _ => quick 325778531684923 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [41, 73] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8008988585 7821273600 [73] := branch (takeCase (fun _ => quick 99526140181 (by decide)) (takeCase (fun _ => quick 6987367807597 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 328368531985 320858438400 [73] := branch (takeCase (fun _ => quick 3828118513421 (by decide)) (takeCase (fun _ => quick 89011101324197 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 13463109811385 13155382195200 [73] := branch (takeCase (fun _ => quick 30841943759941 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 551987502266785 539370856224000 [73] := branch (takeCase (fun _ => quick 2558332513290941 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [41, 73] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 184206737455 179889907680 [73] := branch (takeCase (fun _ => quick 2367797043251 (by decide)) (takeCase (fun _ => quick 14431020926267 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 7552476235655 7379769307920 [73] := branch (takeCase (fun _ => quick 60755781755419 (by decide)) (takeCase (fun _ => quick 5859115551616387 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 309651525661855 302574824717760 [73] := branch (takeCase (fun _ => quick 675499162722947 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [41, 73] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4236754961465 4137468491520 [73] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 173706953420065 169734719306880 [73] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [41, 73] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 97445364113695 95161775919840 [73] := branch (takeCase (fun _ => quick 1288630381485635 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [41, 73] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [41, 73] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 41, 73] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_75 : safe 20998992755 20803112064 1 75 48 :=
  scan_sound 20998992755 20803112064 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(556414329269,0),(303438299875,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(2474442127373,0),(7,0),(3,0),(23,0),(279254918101,0),(3,0),(11,0),(5,0),(3,0),(459887769419,0),(19,0),(3,0),(5,0),(97774033171,0),(3,0),(7,0),(41,0),(3,0),(378927505409,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_171 : safe 20998992755 20803112064 1 171 22 :=
  scan_sound 20998992755 20803112064 1 171 [(3,0),(1436484411683,0),(5,0),(3,0),(85757112893,0),(13,0),(3,0),(5,0),(11,0),(3,0),(739098141209,0),(2758934108263,0),(3,0),(2704815933563,0),(463511685409,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3145301931613,0),(3,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 20998992755 20803112064 1 := block (n:=70) (join z_2_2_1_1_11_75 z_2_2_1_1_11_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_75 : safe 20998992755 20803112064 2 75 48 :=
  scan_sound 20998992755 20803112064 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(52211342657167,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(316144567819567,0),(7,0),(3,0),(73,0),(13,0),(3,0),(11,0),(5,0),(3,0),(24404997327967,0),(389599224660535,0),(3,0),(5,0),(290515685226607,0),(3,0),(7,0),(19,0),(3,0),(292334077366039,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_171 : safe 20998992755 20803112064 2 171 22 :=
  scan_sound 20998992755 20803112064 2 171 [(3,0),(460428912287887,0),(5,0),(3,0),(597145210717903,0),(181061438031007,0),(3,0),(5,0),(11,0),(3,0),(169,0),(733402572809383,0),(3,0),(19,0),(743773590448855,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 20998992755 20803112064 2 := block (n:=70) (join z_2_2_1_1_12_75 z_2_2_1_1_12_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_75 : safe 20998992755 20803112064 3 75 48 :=
  scan_sound 20998992755 20803112064 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(38308047128109029,0),(7,0),(3,0),(115,0),(661866995607613,0),(3,0),(11,0),(5,0),(3,0),(11100354785301539,0),(247,0),(3,0),(5,0),(240068312164987,0),(3,0),(7,0),(205,0),(3,0),(8052601710369809,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_171 : safe 20998992755 20803112064 3 171 22 :=
  scan_sound 20998992755 20803112064 3 171 [(3,0),(14965,0),(5,0),(3,0),(10610049889350389,0),(13,0),(3,0),(5,0),(11,0),(3,0),(134502565578823577,0),(1313492700915943,0),(3,0),(8148979590870323,0),(10864135390474609,0),(3,0),(7,0),(5,0),(3,0),(11,0),(116375213468352085,0),(3,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 20998992755 20803112064 3 := block (n:=70) (join z_2_2_1_1_13_75 z_2_2_1_1_13_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_75 : safe 20998992755 20803112064 4 75 18 :=
  scan_sound 20998992755 20803112064 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(256246355902971319,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 20998992755 20803112064 4 := block (n:=18) z_2_2_1_1_14_75 (by decide)
private lemma b_2_2_1_1_15 : barrier 20998992755 20803112064 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 20998992755 20803112064 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 20998992755 20803112064 [] := by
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

private lemma row_2_2_1_1 : certified 287657435 281123136 [73] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 137035084399 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 2986208184339007 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 11793954835 11532741984 [73] := branch (takeCase (fun _ => quick 8053194767 (by decide)) (takeCase (fun _ => quick 53491495363799 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 483552148235 472849114752 [73] := branch (takeCase (fun _ => quick 1678132914103 (by decide)) (takeCase (fun _ => quick 213277938875263 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 19825638077635 19386820398240 [73] := branch (takeCase (fun _ => quick 43479265674143 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [41, 73] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6616121005 6477545592 [73] := branch (takeCase (fun _ => quick 15394773857 (by decide)) (takeCase (fun _ => quick 11106095905049 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 271260961205 265733596548 [73] := branch (takeCase (fun _ => quick 19324503965521 (by decide)) (takeCase (fun _ => quick 442117807125409 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 11121699409405 10895231685744 [73] := branch (takeCase (fun _ => quick 248685376931489 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 455989675785605 446704653342780 [73] := branch (takeCase (fun _ => quick 3716840692196113 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [41, 73] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 152170783115 148995262080 [73] := branch (takeCase (fun _ => quick 1746434845495 (by decide)) (takeCase (fun _ => quick 78679134926335 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6239002107715 6112353251520 [73] := branch (takeCase (fun _ => quick 89477131822175 (by decide)) (takeCase (fun _ => quick 101401322766311 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 255799086416315 250610030818560 [73] := branch (takeCase (fun _ => quick 3086075712996679 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [41, 73] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3499928011645 3426902741304 [73] := branch (takeCase (fun _ => quick 67980040862897 (by decide)) (takeCase (fun _ => quick 14055598252987553 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 143497048477445 140584605315876 [73] := branch (takeCase (fun _ => quick 9170541311477665 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [41, 73] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 80498344267835 78818774763456 [73] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [41, 73] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [41, 73] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 41, 73] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5465491265 5342077440 [73] := branch (takeCase (fun _ => quick 28008171421 (by decide)) (takeCase (fun _ => quick 61766338741 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 224085141865 219152367360 [73] := branch (takeCase (fun _ => quick 1073126577749 (by decide)) (takeCase (fun _ => quick 1369242119597 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 9187490816465 8985374254080 [73] := branch (takeCase (fun _ => quick 128624898389581 (by decide)) (takeCase (fun _ => quick 8905923226210789 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 376687123475065 368400471609600 [73] := branch (takeCase (fun _ => quick 1500092862198149 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [41, 73] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 125706299095 123090367680 [73] := branch (takeCase (fun _ => quick 66960138731 (by decide)) (takeCase (fun _ => quick 127649338119059 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5153958262895 5049635797920 [73] := branch (takeCase (fun _ => quick 3730799539891 (by decide)) (takeCase (fun _ => quick 4759547282971291 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 211312288778695 207037998437760 [73] := branch (takeCase (fun _ => quick 1366746363564347 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [41, 73] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2891244879185 2831301043200 [73] := branch (takeCase (fun _ => quick 31917190342861 (by decide)) (takeCase (fun _ => quick 2403102558012517 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 118541040046585 116150754700800 [73] := branch (takeCase (fun _ => quick 1486105302414341 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [41, 73] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 66498632221255 65120146580160 [73] := branch (takeCase (fun _ => quick 654212236085435 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [41, 73] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [41, 73] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 41, 73] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 103844334035 101500209216 [73] := branch (takeCase (fun _ => quick 2148907614991 (by decide)) (takeCase (fun _ => quick 525544684685719 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4257617695435 4163925249504 [73] := branch (takeCase (fun _ => quick 101581975315895 (by decide)) (takeCase (fun _ => quick 826190973741695 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 174562325512835 170723351901312 [73] := branch (takeCase (fun _ => quick 11931108623720479 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [41, 73] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2388419682805 2338733987352 [73] := branch (takeCase (fun _ => quick 128352184268009 (by decide)) (takeCase (fun _ => quick 4072308735359777 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 97925206995005 95943777623988 [73] := branch (takeCase (fun _ => quick 11673303437689 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [41, 73] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 54933652704515 53795110884480 [73] := branch (takeCase (fun _ => quick 127634531333023 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [41, 73] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [41, 73] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 41, 73] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1973042346665 1928504712960 [73] := branch (takeCase (fun _ => quick 25191879909397 (by decide)) (takeCase (fun _ => quick 935553641390701 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 80894736213265 79114610010240 [73] := branch (takeCase (fun _ => quick 1143366590589197 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [41, 73] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 45379973973295 44435962761120 [73] := branch (takeCase (fun _ => quick 532584210682355 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [41, 73] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [41, 73] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 41, 73] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 37487804586635 36641590284096 [73] := branch (takeCase (fun _ => quick 1062929666832055 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [41, 73] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [41, 73] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 41, 73] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 712268287146065 696190216135680 [73] := branch (takeCase (fun _ => quick 1934396724623821 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [41, 73] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [41, 73] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 41, 73] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [41, 73] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 41, 73] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [41, 73] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 41, 73] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 41, 73] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_75 : safe 14367731885 14202316800 1 75 48 :=
  scan_sound 14367731885 14202316800 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(182149803617,0),(7,0),(3,0),(5,0),(145223360089,0),(3,0),(139078212293,0),(65,0),(3,0),(245163432299,0),(114850735357,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(346744185799,0),(3,0),(363650527763,0),(7,0),(3,0),(115,0),(264986305867,0),(3,0),(11,0),(5,0),(3,0),(161988089237,0),(95,0),(3,0),(5,0),(212641872589,0),(3,0),(7,0),(205,0),(3,0),(257704601759,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_171 : safe 14367731885 14202316800 1 171 2 :=
  scan_sound 14367731885 14202316800 1 171 [(3,0),(108090048701,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 14367731885 14202316800 1 := block (n:=50) (join z_3_1_1_1_11_75 z_3_1_1_1_11_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_75 : safe 14367731885 14202316800 2 75 48 :=
  scan_sound 14367731885 14202316800 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1551375770953,0),(7,0),(3,0),(5,0),(24386933659897,0),(3,0),(12869379117793,0),(11946228584137,0),(3,0),(65,0),(14544043664593,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(31947117996217,0),(3,0),(26594131471153,0),(7,0),(3,0),(365,0),(65,0),(3,0),(11,0),(5,0),(3,0),(56953673855233,0),(36066118249513,0),(3,0),(5,0),(2729429496817,0),(3,0),(7,0),(95,0),(3,0),(39962015119177,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_171 : safe 14367731885 14202316800 2 171 2 :=
  scan_sound 14367731885 14202316800 2 171 [(3,0),(66255253613137,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 14367731885 14202316800 2 := block (n:=50) (join z_3_1_1_1_12_75 z_3_1_1_1_12_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_75 : safe 14367731885 14202316800 3 75 48 :=
  scan_sound 14367731885 14202316800 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1569176041342577,0),(7,0),(3,0),(5,0),(1246726999107481,0),(3,0),(2703712590688973,0),(65,0),(3,0),(3336594534509891,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5447334732851911,0),(3,0),(4403863231375163,0),(7,0),(3,0),(115,0),(5725352786182627,0),(3,0),(11,0),(5,0),(3,0),(433394064635837,0),(1235,0),(3,0),(5,0),(686863533923941,0),(3,0),(7,0),(205,0),(3,0),(2908195957943951,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_171 : safe 14367731885 14202316800 3 171 2 :=
  scan_sound 14367731885 14202316800 3 171 [(3,0),(14965,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 14367731885 14202316800 3 := block (n:=50) (join z_3_1_1_1_13_75 z_3_1_1_1_13_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_75 : safe 14367731885 14202316800 4 75 22 :=
  scan_sound 14367731885 14202316800 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(125522083723512793,0),(7,0),(3,0),(5,0),(164047127954377273,0),(3,0),(183831013660208713,0),(240649909181277913,0),(3,0),(73051862433176713,0),(266614660161193513,0),(3,0),(183847009169415673,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 14367731885 14202316800 4 := block (n:=22) z_3_1_1_1_14_75 (by decide)
private lemma b_3_1_1_1_15 : barrier 14367731885 14202316800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 14367731885 14202316800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 14367731885 14202316800 [] := by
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

private lemma row_3_1_1_1 : certified 196818245 191923200 [73] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 32390880241 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (takeCase (fun _ => quick 504059465395489 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 8069548045 7873420800 [73] := branch (takeCase (fun _ => quick 34388987153 (by decide)) (takeCase (fun _ => quick 2477211984521 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 330851469845 322814822400 [73] := branch (takeCase (fun _ => quick 2427640257193 (by decide)) (takeCase (fun _ => quick 227896298751841 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 13564910263645 13235412288000 [73] := branch (takeCase (fun _ => quick 42892368909953 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 556161320809445 542651908377600 [73] := branch (takeCase (fun _ => quick 541355780155033 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [41, 73] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4526819635 4422230400 [73] := branch (takeCase (fun _ => quick 57569956271 (by decide)) (takeCase (fun _ => quick 841497033527 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 185599605035 181416737600 [73] := branch (takeCase (fun _ => quick 2530882953751 (by decide)) (takeCase (fun _ => quick 164565236700127 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 7609583806435 7438191532800 [73] := branch (takeCase (fun _ => quick 77456893422911 (by decide)) (takeCase (fun _ => quick 6430470785431367 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 311992936063835 304965958136000 [73] := branch (takeCase (fun _ => quick 3036294151955111 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [41, 73] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 104116851605 101719296000 [73] := branch (takeCase (fun _ => quick 1181650393897 (by decide)) (takeCase (fun _ => quick 29839448529889 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4268790915805 4172913024000 [73] := branch (takeCase (fun _ => quick 47162730754817 (by decide)) (takeCase (fun _ => quick 4491466465403129 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 175020427548005 171091855872000 [73] := branch (takeCase (fun _ => quick 1140943966701337 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [41, 73] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2394687586915 2339551804800 [73] := branch (takeCase (fun _ => quick 9271576774079 (by decide)) (takeCase (fun _ => quick 5767571156423 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 98182191063515 95977327611200 [73] := branch (takeCase (fun _ => quick 1167535319338279 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [41, 73] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 55077814499045 53809699507200 [73] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [41, 73] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [41, 73] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 41, 73] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_75 : safe 272986905815 270554135040 1 75 48 :=
  scan_sound 272986905815 270554135040 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1396554933761,0),(7,0),(3,0),(115,0),(1819135861993,0),(3,0),(11,0),(5,0),(3,0),(1515466250423,0),(95,0),(3,0),(5,0),(3677123589535,0),(3,0),(7,0),(205,0),(3,0),(3537292746437,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_11_171 : safe 272986905815 270554135040 1 171 27 :=
  scan_sound 272986905815 270554135040 1 171 [(3,0),(7012200120815,0),(5,0),(3,0),(7609675075313,0),(65,0),(3,0),(5,0),(11,0),(3,0),(2100123302717,0),(4760350891075,0),(3,0),(8397615757991,0),(7388711017573,0),(3,0),(7,0),(5,0),(3,0),(11,0),(6257622180241,0),(3,0),(5,0),(7,0),(3,0),(13,0),(3708896775901,0)] (by decide)
private lemma b_3_2_1_1_11 : barrier 272986905815 270554135040 1 := block (n:=75) (join z_3_2_1_1_11_75 z_3_2_1_1_11_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_75 : safe 272986905815 270554135040 2 75 48 :=
  scan_sound 272986905815 270554135040 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(263546084524075,0),(7,0),(3,0),(365,0),(65,0),(3,0),(11,0),(5,0),(3,0),(373228160664859,0),(665021916790867,0),(3,0),(5,0),(472248263813227,0),(3,0),(7,0),(95,0),(3,0),(393447071840947,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_12_171 : safe 272986905815 270554135040 2 171 27 :=
  scan_sound 272986905815 270554135040 2 171 [(3,0),(1244455997351563,0),(5,0),(3,0),(742152855382987,0),(1316577284016475,0),(3,0),(5,0),(11,0),(3,0),(845,0),(245991457085443,0),(3,0),(95,0),(302232774269299,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(537482733682627,0)] (by decide)
private lemma b_3_2_1_1_12 : barrier 272986905815 270554135040 2 := block (n:=75) (join z_3_2_1_1_12_75 z_3_2_1_1_12_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_13_75 : safe 272986905815 270554135040 3 75 48 :=
  scan_sound 272986905815 270554135040 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(96448082514841913,0),(7,0),(3,0),(115,0),(47818832964514033,0),(3,0),(11,0),(5,0),(3,0),(128972028008784623,0),(1235,0),(3,0),(5,0),(34388908935644839,0),(3,0),(7,0),(205,0),(3,0),(154257827900964629,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_2_1_1_13_171 : safe 272986905815 270554135040 3 171 8 :=
  scan_sound 272986905815 270554135040 3 171 [(3,0),(14965,0),(5,0),(3,0),(164122417430455433,0),(65,0),(3,0),(5,0)] (by decide)
private lemma b_3_2_1_1_13 : barrier 272986905815 270554135040 3 := block (n:=56) (join z_3_2_1_1_13_75 z_3_2_1_1_13_171) (by decide)
private lemma b_3_2_1_1_14 : barrier 272986905815 270554135040 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_2_1_1_15 : barrier 272986905815 270554135040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_2_1_1_16 : barrier 272986905815 270554135040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_2_1_1_1 : certified 272986905815 270554135040 [] := by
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

private lemma row_3_2_1_1 : certified 3739546655 3656136960 [73] := branch (takeCase row_3_2_1_1_1 (takeCase (fun _ => quick 3923054857579 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 153321412855 149988666240 [73] := branch (takeCase (fun _ => quick 758619729611 (by decide)) (takeCase (fun _ => quick 23706546677747 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 6286177927055 6149622366720 [73] := branch (takeCase (fun _ => quick 78317937991123 (by decide)) (takeCase (fun _ => quick 2616313485806395 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 257733295009255 252134604086400 [73] := branch (takeCase (fun _ => quick 1506956686090907 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [41, 73] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 86009573065 84243489120 [73] := branch (takeCase (fun _ => quick 226245568373 (by decide)) (takeCase (fun _ => quick 76087894958189 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3526392495665 3455988851280 [73] := branch (takeCase (fun _ => quick 19613351719501 (by decide)) (takeCase (fun _ => quick 1021357151971189 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 144582092322265 141697548699840 [73] := branch (takeCase (fun _ => quick 414289026797477 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [41, 73] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1978220180495 1937752588800 [73] := branch (takeCase (fun _ => quick 27726735522643 (by decide)) (takeCase (fun _ => quick 695210116437691 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 81107027400295 79493993107200 [73] := branch (takeCase (fun _ => quick 1091067873287963 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [41, 73] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 45499064151385 44568461881440 [73] := branch (takeCase (fun _ => quick 378633429963941 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [41, 73] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [41, 73] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 41, 73] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 71051386445 69476198400 [73] := branch (takeCase (fun _ => quick 802153812433 (by decide)) (takeCase (fun _ => quick 56576224996681 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 2913106844245 2850178329600 [73] := branch (takeCase (fun _ => quick 4022684834153 (by decide)) (takeCase (fun _ => quick 2493492621206561 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 119437380614045 116858965708800 [73] := branch (takeCase (fun _ => quick 1578473914742593 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [41, 73] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1634181888235 1600847404800 [73] := branch (takeCase (fun _ => quick 19232559532631 (by decide)) (takeCase (fun _ => quick 1588847934810527 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 67001457417635 65672859011200 [73] := branch (takeCase (fun _ => quick 403049671576191 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [41, 73] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 37586183429405 36822385152000 [73] := branch (takeCase (fun _ => quick 206370253910977 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [41, 73] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [41, 73] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 41, 73] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1349976342455 1320057365760 [73] := branch (takeCase (fun _ => quick 6792295750411 (by decide)) (takeCase (fun _ => quick 404186112677299 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 55349030040655 54153781933440 [73] := branch (takeCase (fun _ => quick 59751920696339 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [41, 73] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 31049455876465 30416321802720 [73] := branch (takeCase (fun _ => quick 431663280564269 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [41, 73] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 714137485158695 699630403852800 [73] := branch (takeCase (fun _ => quick 9163570591986523 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [41, 73] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [41, 73] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 41, 73] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 25649550506645 25081099545600 [73] := branch (takeCase (fun _ => quick 331830982172713 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [41, 73] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 589939661652835 577910335363200 [73] := branch (takeCase (fun _ => quick 3106418116105151 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [41, 73] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [41, 73] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 41, 73] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 487341459626255 476540900962560 [73] := branch (takeCase (fun _ => quick 502333498666579 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [41, 73] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [41, 73] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 41, 73] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [41, 73] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 41, 73] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [41, 73] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 41, 73] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 41, 73] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 2558637185 2495082240 [73] := branch (takeCase (fun _ => quick 30631296349 (by decide)) (takeCase (fun _ => quick 1509342807925 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 104904124585 102357778560 [73] := branch (takeCase (fun _ => quick 1394309942549 (by decide)) (takeCase (fun _ => quick 8306995444589 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4301069107985 4196728327680 [73] := branch (takeCase (fun _ => quick 2216551915021 (by decide)) (takeCase (fun _ => quick 2321602985168293 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 176343833427385 172065920841600 [73] := branch (takeCase (fun _ => quick 278708408310341 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [41, 73] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 58848655255 57490853280 [73] := branch (takeCase (fun _ => quick 195400376939 (by decide)) (takeCase (fun _ => quick 36556936324787 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2412794865455 2358493814320 [73] := branch (takeCase (fun _ => quick 18132333010003 (by decide)) (takeCase (fun _ => quick 2481222340115851 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 98924589483655 96699615216960 [73] := branch (takeCase (fun _ => quick 299064607449851 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [41, 73] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1353519070865 1322393587200 [73] := branch (takeCase (fun _ => quick 2851690697869 (by decide)) (takeCase (fun _ => quick 1388987090351653 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 55494281905465 54249622636800 [73] := branch (takeCase (fun _ => quick 409307824764869 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [41, 73] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 31130938629895 30415156467360 [73] := branch (takeCase (fun _ => quick 154480490115899 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [41, 73] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 716011588487585 699548702711040 [73] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [41, 73] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [41, 73] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 41, 73] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 48614106515 47531316672 [73] := branch (takeCase (fun _ => quick 737727094351 (by decide)) (takeCase (fun _ => quick 249618536454871 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1993178367115 1949915681568 [73] := branch (takeCase (fun _ => quick 51539953244087 (by decide)) (takeCase (fun _ => quick 9342431523064415 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 81720313051715 79947674642304 [73] := branch (takeCase (fun _ => quick 4182023910897247 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [41, 73] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1118124449845 1095200754984 [73] := branch (takeCase (fun _ => quick 74539308338489 (by decide)) (takeCase (fun _ => quick 3318234145761449 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 45843102443645 44929307162796 [73] := branch (takeCase (fun _ => quick 2059472560705489 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [41, 73] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 25716862346435 25191597836160 [73] := branch (takeCase (fun _ => quick 51138801720031 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [41, 73] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 591487833968005 579408730703208 [73] := branch (takeCase (fun _ => quick 8744484047933321 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [41, 73] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [41, 73] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 41, 73] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 923668023785 903219770880 [73] := branch (takeCase (fun _ => quick 3383170316245 (by decide)) (takeCase (fun _ => quick 332352034091821 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 37870388975185 37053515838720 [73] := branch (takeCase (fun _ => quick 373662605871053 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [41, 73] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_2_1 : certified 21244364547055 20811688887360 [73] := branch (takeCase (fun _ => quick 235727754833651 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [41, 73] := branch (takeCase row_4_3_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 488620384582265 478706478566400 [73] := branch (takeCase (fun _ => quick 127845628959109 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [41, 73] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [41, 73] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 41, 73] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 17549692451915 17161300400832 [73] := branch (takeCase (fun _ => quick 284580312758263 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 719537390528515 704021918824608 [73] := branch (takeCase (fun _ => quick 7735705029029663 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [41, 73] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 403642926394045 395424963402504 [73] := branch (takeCase (fun _ => quick 19160342693803313 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [41, 73] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [41, 73] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 41, 73] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 333444156586385 326064832369920 [73] := branch (takeCase (fun _ => quick 4354363708434829 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [41, 73] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [41, 73] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 41, 73] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [41, 73] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 41, 73] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [41, 73] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 41, 73] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [41, 73] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 41, 73] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 41, 73] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 33262283405 32436149760 [73] := branch (takeCase (fun _ => quick 68226819217 (by decide)) (takeCase (fun _ => quick 1211736094729 (by decide)) (takeCase (fun _ => quick 2665 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1363753619605 1330654429440 [73] := branch (takeCase (fun _ => quick 2635554774569 (by decide)) (takeCase (fun _ => quick 1205791297991393 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 55913898403805 54557603896320 [73] := branch (takeCase (fun _ => quick 23176617011713 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [41, 73] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 765032518315 747382950720 [73] := branch (takeCase (fun _ => quick 437798825879 (by decide)) (takeCase (fun _ => quick 790276443588383 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 31366333250915 30660495811680 [73] := branch (takeCase (fun _ => quick 447182657632639 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [41, 73] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 17595747921245 17191159372800 [73] := branch (takeCase (fun _ => quick 182352974493313 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 721425664771045 705246847603200 [73] := branch (takeCase (fun _ => quick 835553334909593 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [41, 73] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 404702202188635 395398017080640 [73] := branch (takeCase (fun _ => quick 5272641315017255 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [41, 73] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [41, 73] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 41, 73] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 631983384695 617908652928 [73] := branch (takeCase (fun _ => quick 2984985197899 (by decide)) (takeCase (fun _ => quick 2059742042969587 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 25911318772495 25348966880832 [73] := branch (takeCase (fun _ => quick 1129156976122835 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [41, 73] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 14535617847985 14237645211216 [73] := branch (takeCase (fun _ => quick 924657693512909 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 595960331767385 584082445212504 [73] := branch (takeCase (fun _ => quick 31978872890465509 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [41, 73] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 334319210503655 327491586051840 [73] := branch (takeCase (fun _ => quick 4036273736885659 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [41, 73] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [41, 73] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 41, 73] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 12007684309205 11741886213120 [73] := branch (takeCase (fun _ => quick 27621304635625 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 492315056677405 481696903457280 [73] := branch (takeCase (fun _ => quick 1809316927134401 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [41, 73] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 276176739111715 270552628160640 [73] := branch (takeCase (fun _ => quick 791081015290367 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [41, 73] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [41, 73] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 41, 73] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 228146001874895 223097459856768 [73] := branch (takeCase (fun _ => quick 14998808306133907 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [41, 73] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [41, 73] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 41, 73] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [41, 73] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [41, 73] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 41, 73] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [41, 73] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [41, 73] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 41, 73] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [41, 73] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 41, 73] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 41, 73] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 432409684265 421670027520 [73] := branch (takeCase (fun _ => quick 2071574685589 (by decide)) (takeCase (fun _ => quick 130471134303469 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 17728797054865 17298510890880 [73] := branch (takeCase (fun _ => quick 192273289419149 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 726880679249465 709248986288640 [73] := branch (takeCase (fun _ => quick 8250024135164101 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [41, 73] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 9945422738095 9715980217440 [73] := branch (takeCase (fun _ => quick 72152253935795 (by decide)) (takeCase (fun _ => quick 1784549544599483 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 407762332261895 398586521777360 [73] := branch (takeCase (fun _ => quick 3675167681295035 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [41, 73] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 228744722976185 223485114585600 [73] := branch (takeCase (fun _ => quick 405414538584901 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [41, 73] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [41, 73] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 41, 73] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 8215784001035 8032814024256 [73] := branch (takeCase (fun _ => quick 228141523181623 (by decide)) (takeCase (fun _ => quick 17735507165615935 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 336847144042435 329536632471264 [73] := branch (takeCase (fun _ => quick 8094897368443871 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [41, 73] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 188963032023805 185089423142232 [73] := branch (takeCase (fun _ => quick 3697097251388129 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [41, 73] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [41, 73] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [41, 73] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 41, 73] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 156099896019665 152644549962240 [73] := branch (takeCase (fun _ => quick 2225244676560205 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [41, 73] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [41, 73] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [41, 73] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 41, 73] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [41, 73] := branch (capEnd (by decide))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [41, 73] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 41, 73] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [41, 73] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 41, 73] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [41, 73] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 41, 73] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 41, 73] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5621325895445 5481710438400 [73] := branch (takeCase (fun _ => quick 32702860556713 (by decide)) (takeCase (fun _ => quick 1795670607005281 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 230474361713245 224880644889600 [73] := branch (takeCase (fun _ => quick 2057204319935873 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [41, 73] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 129290495595235 126307744684800 [73] := branch (takeCase (fun _ => quick 1175445349250111 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [41, 73] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [41, 73] := branch (capEnd (by decide))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [41, 73] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 41, 73] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 106805192013455 104426583851520 [73] := branch (takeCase (fun _ => quick 923392915413715 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [41, 73] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [41, 73] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 41, 73] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [41, 73] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 41, 73] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [41, 73] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 41, 73] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [41, 73] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 41, 73] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 41, 73] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 73077236640785 71262235779840 [73] := branch (takeCase (fun _ => quick 927488349864205 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [41, 73] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [41, 73] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 41, 73] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [41, 73] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 41, 73] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [41, 73] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 41, 73] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [41, 73] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 41, 73] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 41, 73] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [41, 73] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 41, 73] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [41, 73] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 41, 73] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [41, 73] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 41, 73] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 41, 73] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [41, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [41, 73] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 41, 73] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [41, 73] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 41, 73] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 41, 73] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [41, 73] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 41, 73] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 41, 73] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [41, 73] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 41, 73] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 41, 73] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 41, 73] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 41, 73] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 41, 73] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 41, 73] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 41, 57, 65, 69, 73, 95, 115, 123, 195, 205, 219, 247, 285, 299, 345, 365, 437, 533, 615, 741, 779, 897, 943, 949, 1095, 1235, 1311, 1387, 1495, 1599, 1679, 2185, 2337, 2665, 2829, 2847, 2993, 3705, 3895, 4161, 4485, 4715, 4745, 5037, 5681, 6555, 6935, 7995, 8395, 8979, 10127, 11685, 12259, 14145, 14235, 14965, 17043, 17917, 18031, 20805, 21827, 25185, 28405, 30381, 31901, 36777, 38909, 44895, 50635, 53751, 54093, 56867, 61295, 65481, 68839, 85215, 89585, 90155, 95703, 109135, 116727, 151905, 159505, 170601, 183885, 194545, 206517, 232921, 268755, 270465, 284335, 327405, 344195, 414713, 478515, 583635, 698763, 739271, 853005, 894907, 1032585, 1164605, 1244139, 1307941, 2073565, 2217813, 2684721, 3493815, 3696355, 3923823, 4474535, 6220695, 6539705, 11089065, 13423605, 17003233, 19619115, 51009699, 85016165]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 255048495 39 31 246209745 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 75 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*41^g*73^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*41^g*73^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 41 g*geomSum 73 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 255048495 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 41)) (Nat.le_self_pow hh.ne' 73))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 75^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 75^8 ≤ m := by
      rw [show 75^8=75^7*75 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 255048495*75^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 75 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 75) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=73) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*41^g*73^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*41^g) (73^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (41^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 41),
      sigSum (by norm_num : Nat.Prime 73)]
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
  have lim : 3*N*75^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 255048495 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*41^(g-1)*73^(h-1)*m
  have en : 3*N*m = 255048495*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 73) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (51009699*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 255048495*M = 51009699*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (51009699*M) := (show Odd 51009699 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 73 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (41, 1, false), (73, 1, false)] 75 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*41^e5*73^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := caseK
