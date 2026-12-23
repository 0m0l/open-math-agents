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

private def limit (N D : ℕ) := max 69 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*69*(3000000*69) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*69+1) ≤ N*u*(3000000*69) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*69+1) ≤ N*u^2*(3000000*69))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 69 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*69^3*(3000000*69)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*69 ≤ q := by omega
  have pp : 69 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*69 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 69^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<69) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 69^3 ≤ p^a*q^(b-1) := by
      have l : 69^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 69^3=69*69^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 69 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*69+1) ≤ N*p^a*(3000000*69) := by
    have t : D*(u+1)*(3000000*69+1) ≤ N*u*(3000000*69) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*69+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*69 ≤ q-3000000*69 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    69 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 69 n)
    (cap : 10^21 ≤ 3*(N*(69+2*n)^a)*(69+2*n) ∨
      D*(69+2*n)^2 ≤ N*(68+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 69+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (68+2*n) (by omega)
      rw [show 68+2*n+1 = 69+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (68+2*n)^2*x) eq
      have pos : 0 < (68+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-34) (by omega)
  rw [show 69+2*(k-34)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*69^2≤N*68^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*69^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*69^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*69^2) :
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
private lemma z_1_1_1_1_11_69 : safe 78028535 76769280 1 69 28 :=
  scan_sound 78028535 76769280 1 69 [(3,0),(995692421,55),(1029407947,52),(3,0),(7,0),(1126531117,44),(3,0),(65915441,39),(5,0),(3,0),(232261787,34),(7,0),(3,0),(5,0),(1379366083,30),(3,0),(338746535,27),(65,0),(3,0),(758842985,24),(1246102927,23),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 78028535 76769280 1 := block (n:=28) z_1_1_1_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_69 : safe 78028535 76769280 2 69 28 :=
  scan_sound 78028535 76769280 2 69 [(3,0),(60306021331,0),(68082582643,0),(3,0),(7,0),(55524668611,0),(3,0),(95,0),(5,0),(3,0),(52466735635,0),(7,0),(3,0),(5,0),(41379407779,0),(3,0),(53285642779,0),(100300268179,0),(3,0),(65,0),(73683740779,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 78028535 76769280 2 := block (n:=28) z_1_1_1_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_69 : safe 78028535 76769280 3 69 28 :=
  scan_sound 78028535 76769280 3 69 [(3,0),(156679557653,0),(2665,0),(3,0),(7,0),(6875144457037,0),(3,0),(65,0),(5,0),(3,0),(4426366625867,0),(7,0),(3,0),(5,0),(204219430531,0),(3,0),(6056831604863,0),(65,0),(3,0),(4823809937201,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 78028535 76769280 3 := block (n:=28) z_1_1_1_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_69 : safe 78028535 76769280 4 69 28 :=
  scan_sound 78028535 76769280 4 69 [(3,0),(203075381306563,0),(195929480644099,0),(3,0),(7,0),(604760844900259,0),(3,0),(446697537964723,0),(5,0),(3,0),(199466720627011,0),(7,0),(3,0),(5,0),(1179961674916195,0),(3,0),(678143827309843,0),(1091187095413315,0),(3,0),(825892659307987,0),(145121115753907,0),(3,0),(2116836369938083,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 78028535 76769280 4 := block (n:=28) z_1_1_1_1_14_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_69 : safe 78028535 76769280 5 69 28 :=
  scan_sound 78028535 76769280 5 69 [(3,0),(16773182689128869,0),(22783856594775019,0),(3,0),(7,0),(23110003955624557,0),(3,0),(95,0),(5,0),(3,0),(46634588546106107,0),(7,0),(3,0),(5,0),(335,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(80828466870850207,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 78028535 76769280 5 := block (n:=28) z_1_1_1_1_15_69 (by decide)
private lemma b_1_1_1_1_16 : barrier 78028535 76769280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 78028535 76769280 [] := by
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
private lemma z_1_1_1_1_21_69 : safe 5227911845 5144670720 1 69 29 :=
  scan_sound 5227911845 5144670720 1 69 [(3,0),(30939117719,0),(8216048857,0),(3,0),(7,0),(52813049551,0),(3,0),(22151906939,0),(5,0),(3,0),(9074340041,0),(7,0),(3,0),(5,0),(44052231553,0),(3,0),(10196693453,0),(65,0),(3,0),(13952209379,0),(74903627461,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 5227911845 5144670720 1 := block (n:=29) z_1_1_1_1_21_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_69 : safe 5227911845 5144670720 2 69 29 :=
  scan_sound 5227911845 5144670720 2 69 [(3,0),(3127337641777,0),(2370494916625,0),(3,0),(7,0),(308918954881,0),(3,0),(95,0),(5,0),(3,0),(4399130695153,0),(7,0),(3,0),(5,0),(1576866115873,0),(3,0),(5278797990217,0),(6148127072113,0),(3,0),(65,0),(867531166393,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 5227911845 5144670720 2 := block (n:=29) z_1_1_1_1_22_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_69 : safe 5227911845 5144670720 3 69 29 :=
  scan_sound 5227911845 5144670720 3 69 [(3,0),(227168462834375,0),(2665,0),(3,0),(7,0),(112386272662831,0),(3,0),(65,0),(5,0),(3,0),(110727758568281,0),(7,0),(3,0),(5,0),(784175262612673,0),(3,0),(741522645551381,0),(65,0),(3,0),(948054850254203,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 5227911845 5144670720 3 := block (n:=29) z_1_1_1_1_23_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_69 : safe 5227911845 5144670720 4 69 29 :=
  scan_sound 5227911845 5144670720 4 69 [(3,0),(10839614280728449,0),(1958994969856321,0),(3,0),(7,0),(25820983923966241,0),(3,0),(4723874847071953,0),(5,0),(3,0),(16541398209089281,0),(7,0),(3,0),(5,0),(34252848434649697,0),(3,0),(84995669938157809,0),(27112160896745473,0),(3,0),(10404694660992817,0),(105030967888822225,0),(3,0),(51301257196582945,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 5227911845 5144670720 4 := block (n:=29) z_1_1_1_1_24_69 (by decide)
private lemma b_1_1_1_1_25 : barrier 5227911845 5144670720 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 5227911845 5144670720 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 5227911845 5144670720 [] := by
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

private lemma row_1_1_1_1 : certified 1164605 1128960 [67] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 33897395467 (by decide)) (takeCase (fun _ => quick 3582374864281 (by decide)) (takeCase (fun _ => quick 179990488735987 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_69 : safe 3199169935 3149368320 1 69 30 :=
  scan_sound 3199169935 3149368320 1 69 [(3,0),(14448136189,0),(37348994003,0),(3,0),(7,0),(29696618597,0),(3,0),(8716606153,0),(5,0),(3,0),(8596067107,0),(7,0),(3,0),(5,0),(38822351627,0),(3,0),(43421423695,0),(65,0),(3,0),(22514207809,0),(24181419767,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(61165239125,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 3199169935 3149368320 1 := block (n:=30) z_1_1_1_2_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_69 : safe 3199169935 3149368320 2 69 30 :=
  scan_sound 3199169935 3149368320 2 69 [(3,0),(2562387616667,0),(2946870805307,0),(3,0),(7,0),(2883993351947,0),(3,0),(95,0),(5,0),(3,0),(2130775182299,0),(7,0),(3,0),(5,0),(5080344317675,0),(3,0),(5162250827939,0),(1640523003995,0),(3,0),(65,0),(4490100012659,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9913463097899,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 3199169935 3149368320 2 := block (n:=30) z_1_1_1_2_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_69 : safe 3199169935 3149368320 3 69 30 :=
  scan_sound 3199169935 3149368320 3 69 [(3,0),(75590234394637,0),(2665,0),(3,0),(7,0),(92457860990597,0),(3,0),(65,0),(5,0),(3,0),(103799243903827,0),(7,0),(3,0),(5,0),(531371089602251,0),(3,0),(333536675088487,0),(65,0),(3,0),(46316122658761,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1071457709756501,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 3199169935 3149368320 3 := block (n:=30) z_1_1_1_2_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_69 : safe 3199169935 3149368320 4 69 30 :=
  scan_sound 3199169935 3149368320 4 69 [(3,0),(14089383724131083,0),(11038510649816651,0),(3,0),(7,0),(3157220101413611,0),(3,0),(11251104561208187,0),(5,0),(3,0),(12825560454253451,0),(7,0),(3,0),(5,0),(41380671689700011,0),(3,0),(65016455599491803,0),(61170633201590411,0),(3,0),(79143776623911323,0),(18120005500060283,0),(3,0),(10973111358259691,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(113754819153693995,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 3199169935 3149368320 4 := block (n:=30) z_1_1_1_2_14_69 (by decide)
private lemma b_1_1_1_2_15 : barrier 3199169935 3149368320 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 3199169935 3149368320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 3199169935 3149368320 [] := by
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

private lemma row_1_1_1_2 : certified 47748805 46314240 [67] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 32305687289 (by decide)) (takeCase (fun _ => quick 1975951794707 (by decide)) (takeCase (fun _ => quick 164160277740785 (by decide)) (takeCase (fun _ => quick 7854088416677819 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 1957701005 1898910720 [67] := branch (takeCase (fun _ => quick 8007335731 (by decide)) (takeCase (fun _ => quick 427629502033 (by decide)) (takeCase (fun _ => quick 67661476542427 (by decide)) (takeCase (fun _ => quick 2594689534979209 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 80265741205 77855366400 [67] := branch (takeCase (fun _ => quick 596424752123 (by decide)) (takeCase (fun _ => quick 562255973609 (by decide)) (takeCase (fun _ => quick 2392639292930147 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 3290895389405 3192070049280 [67] := branch (takeCase (fun _ => quick 42869350050691 (by decide)) (takeCase (fun _ => quick 2001372176530369 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 134926710965605 130874872047360 [67] := branch (takeCase (fun _ => quick 1102054500238283 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [41, 67] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_69 : safe 1794656305 1768892160 1 69 35 :=
  scan_sound 1794656305 1768892160 1 69 [(3,0),(23562728131,1),(22325927789,0),(3,0),(7,0),(395,0),(3,0),(20411812087,0),(5,0),(3,0),(22017013789,0),(7,0),(3,0),(5,0),(30690525749,0),(3,0),(13621582321,0),(65,0),(3,0),(7660188031,0),(7948063049,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(37597503851,0),(3,0),(27645536647,0),(7,0),(3,0),(115,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1794656305 1768892160 1 := block (n:=35) z_1_1_2_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_69 : safe 1794656305 1768892160 2 69 35 :=
  scan_sound 1794656305 1768892160 2 69 [(3,0),(756092290469,0),(1095526319621,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(443698709093,0),(7,0),(3,0),(5,0),(750684098645,0),(3,0),(1258959091613,0),(261817008869,0),(3,0),(65,0),(112934729165,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1836275179541,0),(3,0),(3744926030765,0),(7,0),(3,0),(6446647280261,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1794656305 1768892160 2 := block (n:=35) z_1_1_2_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_69 : safe 1794656305 1768892160 3 69 35 :=
  scan_sound 1794656305 1768892160 3 69 [(3,0),(107837980229299,0),(2665,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(223812531557869,0),(7,0),(3,0),(5,0),(86938073200757,0),(3,0),(165506663292889,0),(65,0),(3,0),(85305373597687,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(339608267197547,0),(3,0),(783782573977615,0),(7,0),(3,0),(115,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1794656305 1768892160 3 := block (n:=35) z_1_1_2_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_69 : safe 1794656305 1768892160 4 69 35 :=
  scan_sound 1794656305 1768892160 4 69 [(3,0),(429662753879861,0),(903887547367157,0),(3,0),(7,0),(395,0),(3,0),(1772449539198917,0),(5,0),(3,0),(13989270838810805,0),(7,0),(3,0),(5,0),(11872211137991573,0),(3,0),(26193734480202341,0),(14636796253913525,0),(3,0),(45245565815066021,0),(43516347326564549,0),(3,0),(15470788332696149,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(89490799638109973,0),(3,0),(72830565022359941,0),(7,0),(3,0),(105348538612946933,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1794656305 1768892160 4 := block (n:=35) z_1_1_2_1_14_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_69 : safe 1794656305 1768892160 5 69 4 :=
  scan_sound 1794656305 1768892160 5 69 [(3,0),(354799986315195811,0),(31099182823040333,0),(3,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1794656305 1768892160 5 := block (n:=4) z_1_1_2_1_15_69 (by decide)
private lemma b_1_1_2_1_16 : barrier 1794656305 1768892160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1794656305 1768892160 [] := by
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

private lemma row_1_1_2_1 : certified 26785915 26013120 [67] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 2981926727 (by decide)) (takeCase (fun _ => quick 408737333549 (by decide)) (takeCase (fun _ => quick 30864751199567 (by decide)) (takeCase (fun _ => quick 3471382020194693 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 1098222515 1067157280 [67] := branch (takeCase (fun _ => quick 200380301 (by decide)) (takeCase (fun _ => quick 727170332431 (by decide)) (takeCase (fun _ => quick 42835801667429 (by decide)) (takeCase (fun _ => quick 3508832152771479 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 45027123115 43754067840 [67] := branch (takeCase (fun _ => quick 142667375429 (by decide)) (takeCase (fun _ => quick 17077578818135 (by decide)) (takeCase (fun _ => quick 2057153340377309 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 1846112047715 1793917400800 [67] := branch (takeCase (fun _ => quick 177467390781 (by decide)) (takeCase (fun _ => quick 880564408625983 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 75690593956315 73550614052160 [67] := branch (takeCase (fun _ => quick 701019749346677 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [41, 67] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_69 : safe 41277095015 40687718400 1 69 36 :=
  scan_sound 41277095015 40687718400 1 69 [(3,0),(298942677557,0),(230333992219,0),(3,0),(7,0),(497757306973,0),(3,0),(105128470049,0),(5,0),(3,0),(572578817003,0),(7,0),(3,0),(5,0),(449349485971,0),(3,0),(740457847607,0),(65,0),(3,0),(743199000281,0),(335376719263,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(645894932941,0),(3,0),(844830612497,0),(7,0),(3,0),(115,0),(775834136953,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 41277095015 40687718400 1 := block (n:=36) z_1_1_3_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_69 : safe 41277095015 40687718400 2 69 36 :=
  scan_sound 41277095015 40687718400 2 69 [(3,0),(39209062097827,0),(39502346390083,0),(3,0),(7,0),(42583062334867,0),(3,0),(95,0),(5,0),(3,0),(2086444494307,0),(7,0),(3,0),(5,0),(12230578764403,0),(3,0),(62703157402987,0),(35912210036323,0),(3,0),(65,0),(80441800251067,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(75925741240243,0),(3,0),(90143287211227,0),(7,0),(3,0),(140048562377923,0),(65,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 41277095015 40687718400 2 := block (n:=36) z_1_1_3_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_69 : safe 41277095015 40687718400 3 69 36 :=
  scan_sound 41277095015 40687718400 3 69 [(3,0),(348074180709317,0),(2665,0),(3,0),(7,0),(946733359593853,0),(3,0),(65,0),(5,0),(3,0),(445151562713243,0),(7,0),(3,0),(5,0),(2929284600240979,0),(3,0),(6790508150448527,0),(65,0),(3,0),(8591489650055969,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(16028699921094349,0),(3,0),(9546995345271497,0),(7,0),(3,0),(115,0),(6243665849390593,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 41277095015 40687718400 3 := block (n:=36) z_1_1_3_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_69 : safe 41277095015 40687718400 4 69 14 :=
  scan_sound 41277095015 40687718400 4 69 [(3,0),(117045492456060307,0),(103035551200682707,0),(3,0),(7,0),(52079982420060787,0),(3,0),(2022496432557187,0),(5,0),(3,0),(115702388904964627,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 41277095015 40687718400 4 := block (n:=14) z_1_1_3_1_14_69 (by decide)
private lemma b_1_1_3_1_15 : barrier 41277095015 40687718400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 41277095015 40687718400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 41277095015 40687718400 [] := by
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

private lemma row_1_1_3_1 : certified 616076045 598348800 [67] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 83685811921 (by decide)) (takeCase (fun _ => quick 28941724768603 (by decide)) (takeCase (fun _ => quick 2181847996898569 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 25259117845 24546547200 [67] := branch (takeCase (fun _ => quick 243953533307 (by decide)) (takeCase (fun _ => quick 3992931293801 (by decide)) (takeCase (fun _ => quick 981830918221283 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1035623831645 1006422681600 [67] := branch (takeCase (fun _ => quick 12300956326147 (by decide)) (takeCase (fun _ => quick 89812295714881 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 42460577097445 41263344192000 [67] := branch (takeCase (fun _ => quick 150697680311627 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [41, 67] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 14169749035 13762069440 [67] := branch (takeCase (fun _ => quick 116542642373 (by decide)) (takeCase (fun _ => quick 7906055916695 (by decide)) (takeCase (fun _ => quick 187811635705181 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 580959710435 564572515360 [67] := branch (takeCase (fun _ => quick 650200020285 (by decide)) (takeCase (fun _ => quick 61027353705151 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 23819348127835 23147800798080 [67] := branch (takeCase (fun _ => quick 152718105938933 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 976593273241235 949060160389600 [67] := branch (takeCase (fun _ => quick 8800783404304749 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [41, 67] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 325904227805 316527644160 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 13362073340005 12985169783040 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 547845006940205 532399497477120 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [41, 67] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7495797239515 7280135862720 [67] := branch (takeCase (fun _ => quick 10243085793653 (by decide)) (takeCase (fun _ => quick 3387676159922087 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 307327686820115 298658906939680 [67] := branch (takeCase (fun _ => quick 3692362701469037 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [41, 67] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 172403336508845 167443124889600 [67] := branch (takeCase (fun _ => quick 2092010102092627 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [41, 67] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [41, 67] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [41, 67] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 41, 67] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_69 : safe 1482542165 1462454784 1 69 40 :=
  scan_sound 1482542165 1462454784 1 69 [(3,0),(0,0),(46009886569,0),(3,0),(7,0),(16376399551,0),(3,0),(97343683883,0),(5,0),(3,0),(16245290585,0),(7,0),(3,0),(5,0),(35590915729,0),(3,0),(123347677085,0),(13,0),(3,0),(56812033811,0),(17772620821,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(76679885435,0),(7,0),(3,0),(23,0),(7161113587,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1482542165 1462454784 1 := block (n:=40) z_1_2_1_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_69 : safe 1482542165 1462454784 2 69 40 :=
  scan_sound 1482542165 1462454784 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(5511884671633,0),(3,0),(19,0),(5,0),(3,0),(1303969187329,0),(7,0),(3,0),(5,0),(11691230459953,0),(3,0),(13178431179481,0),(4792683182977,0),(3,0),(13,0),(14102681618761,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(3855571498153,0),(7,0),(3,0),(14361582795169,0),(13,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1482542165 1462454784 2 := block (n:=40) z_1_2_1_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_69 : safe 1482542165 1462454784 3 69 40 :=
  scan_sound 1482542165 1462454784 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(127575205393183,0),(3,0),(65,0),(5,0),(3,0),(141017048585705,0),(7,0),(3,0),(5,0),(151996638389713,0),(3,0),(1069745669432165,0),(65,0),(3,0),(63459204699179,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1062823768680035,0),(7,0),(3,0),(115,0),(523242556154827,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1482542165 1462454784 3 := block (n:=40) z_1_2_1_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_69 : safe 1482542165 1462454784 4 69 40 :=
  scan_sound 1482542165 1462454784 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(3546489479336497,0),(3,0),(8204541708759265,0),(5,0),(3,0),(68223080550491665,0),(7,0),(3,0),(5,0),(3224594679694705,0),(3,0),(11136288332839681,0),(43040326304848657,0),(3,0),(100632612021345601,0),(155628914916532705,0),(3,0),(208486409363612977,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(83732726856372385,0),(7,0),(3,0),(181558688459099473,0),(41,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1482542165 1462454784 4 := block (n:=40) z_1_2_1_1_14_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_69 : safe 1482542165 1462454784 5 69 5 :=
  scan_sound 1482542165 1462454784 5 69 [(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1482542165 1462454784 5 := block (n:=5) z_1_2_1_1_15_69 (by decide)
private lemma b_1_2_1_1_16 : barrier 1482542165 1462454784 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1482542165 1462454784 [] := by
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_21_69 : safe 99330325055 98005977216 1 69 41 :=
  scan_sound 99330325055 98005977216 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(431682708949,0),(3,0),(3424267323641,0),(5,0),(3,0),(946988700467,0),(7,0),(3,0),(5,0),(5462032647067,0),(3,0),(4205492665247,0),(13,0),(3,0),(4184001475313,0),(1884563139271,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(5814498540905,0),(7,0),(3,0),(23,0),(1630119951505,0),(3,0),(11,0),(5,0),(3,0),(972145558799,0)] (by decide)
private lemma b_1_2_1_1_21 : barrier 99330325055 98005977216 1 := block (n:=41) z_1_2_1_1_21_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_22_69 : safe 99330325055 98005977216 2 69 41 :=
  scan_sound 99330325055 98005977216 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(341213894306587,0),(3,0),(19,0),(5,0),(3,0),(497618921180011,0),(7,0),(3,0),(5,0),(26983704447739,0),(3,0),(49517190623539,0),(174660582011371,0),(3,0),(13,0),(783343099961347,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(839814212289571,0),(7,0),(3,0),(627305937614155,0),(13,0),(3,0),(11,0),(5,0),(3,0),(281203432571923,0)] (by decide)
private lemma b_1_2_1_1_22 : barrier 99330325055 98005977216 2 := block (n:=41) z_1_2_1_1_22_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_23_69 : safe 99330325055 98005977216 3 69 41 :=
  scan_sound 99330325055 98005977216 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(2136868438921717,0),(3,0),(65,0),(5,0),(3,0),(2162253496529507,0),(7,0),(3,0),(5,0),(1299763683328603,0),(3,0),(24397747938773303,0),(65,0),(3,0),(15365334329854457,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(121809404129226593,0),(7,0),(3,0),(115,0),(10676660215169497,0),(3,0),(11,0),(5,0),(3,0),(3052752828335879,0)] (by decide)
private lemma b_1_2_1_1_23 : barrier 99330325055 98005977216 3 := block (n:=41) z_1_2_1_1_23_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_24_69 : safe 99330325055 98005977216 4 69 6 :=
  scan_sound 99330325055 98005977216 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(3263583677243304571,0)] (by decide)
private lemma b_1_2_1_1_24 : barrier 99330325055 98005977216 4 := block (n:=6) z_1_2_1_1_24_69 (by decide)
private lemma b_1_2_1_1_25 : barrier 99330325055 98005977216 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_1_26 : barrier 99330325055 98005977216 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_2 : certified 99330325055 98005977216 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_2_1_1_21
  · exact b_1_2_1_1_22
  · exact b_1_2_1_1_23
  · exact b_1_2_1_1_24
  · exact b_1_2_1_1_25
  · exact b_1_2_1_1_26

private lemma row_1_2_1_1 : certified 22127495 21506688 [67] := branch (takeCase row_1_2_1_1_1 (takeCase row_1_2_1_1_2 (takeCase (fun _ => quick 607357124137 (by decide)) (takeCase (fun _ => quick 77129708143651 (by decide)) (takeCase (fun _ => quick 23720296204187041 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 907227295 882286272 [67] := branch (takeCase (fun _ => quick 11324750729 (by decide)) (takeCase (fun _ => quick 3431327664131 (by decide)) (takeCase (fun _ => quick 14966579316737 (by decide)) (takeCase (fun _ => quick 12317679081628331 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 37196319095 36174249216 [67] := branch (takeCase (fun _ => quick 2451095648353 (by decide)) (takeCase (fun _ => quick 41854555525003 (by decide)) (takeCase (fun _ => quick 1410889678656025 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1525049082895 1483144729920 [67] := branch (takeCase (fun _ => quick 17582940671609 (by decide)) (takeCase (fun _ => quick 1308072891007571 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 62527012398695 60808934438784 [67] := branch (takeCase (fun _ => quick 1976938015540945 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [41, 67] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_2_1 : certified 508932385 495549936 [67] := branch (takeCase (fun _ => quick 10600647863 (by decide)) (takeCase (fun _ => quick 2218136184413 (by decide)) (takeCase (fun _ => quick 3633180643775 (by decide)) (takeCase (fun _ => quick 1233939071024213 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 20866227785 20329346184 [67] := branch (takeCase (fun _ => quick 488498982943 (by decide)) (takeCase (fun _ => quick 37419659892781 (by decide)) (takeCase (fun _ => quick 951775589066599 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 855515339185 833514992352 [67] := branch (takeCase (fun _ => quick 32093518179143 (by decide)) (takeCase (fun _ => quick 3693236555865677 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 35076128906585 34174126485240 [67] := branch (takeCase (fun _ => quick 86234452341967 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [41, 67] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 11705444855 11398544640 [67] := branch (takeCase (fun _ => quick 154087533793 (by decide)) (takeCase (fun _ => quick 8391084260875 (by decide)) (takeCase (fun _ => quick 223825523505817 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 479923239055 467611724160 [67] := branch (takeCase (fun _ => quick 2888196360185 (by decide)) (takeCase (fun _ => quick 238527878441747 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 19676852801255 19172352084480 [67] := branch (takeCase (fun _ => quick 46644113480017 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 806750964851455 786066706857600 [67] := branch (takeCase (fun _ => quick 1948437946460393 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [41, 67] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 269225231665 262167422832 [67] := branch (takeCase (fun _ => quick 10878893000327 (by decide)) (takeCase (fun _ => quick 112475678067869 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 11038234498265 10755106417608 [67] := branch (takeCase (fun _ => quick 102881504746543 (by decide)) (takeCase (fun _ => quick 2014024636750717 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 452567614428865 440965605203424 [67] := branch (takeCase (fun _ => quick 21191443119086039 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [41, 67] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6192180328295 6029851621248 [67] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 253879393460095 247367484366912 [67] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [41, 67] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 142420147550785 138686588184816 [67] := branch (takeCase (fun _ => quick 2417161051156247 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [41, 67] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [41, 67] := branch (capEnd (by decide))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [41, 67] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 41, 67] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_69 : safe 28168301135 27790479360 1 69 40 :=
  scan_sound 28168301135 27790479360 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(299302087717,0),(3,0),(400593428873,0),(5,0),(3,0),(226328814947,0),(7,0),(3,0),(5,0),(50775237451,0),(3,0),(562640567183,0),(65,0),(3,0),(482781945089,0),(494830159927,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(122458876693,0),(3,0),(715090632953,0),(7,0),(3,0),(115,0),(226887489697,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 28168301135 27790479360 1 := block (n:=40) z_1_3_1_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_69 : safe 28168301135 27790479360 2 69 40 :=
  scan_sound 28168301135 27790479360 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(30271419861835,0),(3,0),(95,0),(5,0),(3,0),(12096709835803,0),(7,0),(3,0),(5,0),(22214914757419,0),(3,0),(25800143334115,0),(11532513573019,0),(3,0),(65,0),(62302176853171,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(23591317469803,0),(3,0),(54032441706451,0),(7,0),(3,0),(11450964819451,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 28168301135 27790479360 2 := block (n:=40) z_1_3_1_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_69 : safe 28168301135 27790479360 3 69 40 :=
  scan_sound 28168301135 27790479360 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(1273097715194437,0),(3,0),(65,0),(5,0),(3,0),(3943931555467667,0),(7,0),(3,0),(5,0),(4070110571237131,0),(3,0),(5278982214739367,0),(65,0),(3,0),(5109980058607241,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6963198329159701,0),(3,0),(3429371263105649,0),(7,0),(3,0),(115,0),(7312171088069737,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 28168301135 27790479360 3 := block (n:=40) z_1_3_1_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_69 : safe 28168301135 27790479360 4 69 18 :=
  scan_sound 28168301135 27790479360 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(104725874372420395,0),(3,0),(12067709494893499,0),(5,0),(3,0),(126722027110253515,0),(7,0),(3,0),(5,0),(322906484157986539,0),(3,0),(289159164863024923,0),(248682178562297035,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 28168301135 27790479360 4 := block (n:=18) z_1_3_1_1_14_69 (by decide)
private lemma b_1_3_1_1_15 : barrier 28168301135 27790479360 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 28168301135 27790479360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 28168301135 27790479360 [] := by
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

private lemma row_1_3_1_1 : certified 420422405 408683520 [67] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 111230077369 (by decide)) (takeCase (fun _ => quick 6613445832787 (by decide)) (takeCase (fun _ => quick 1168873291477681 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 17237318605 16765754880 [67] := branch (takeCase (fun _ => quick 49162614131 (by decide)) (takeCase (fun _ => quick 3314747969297 (by decide)) (takeCase (fun _ => quick 432874301926427 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 706730062805 687405680640 [67] := branch (takeCase (fun _ => quick 2684339207227 (by decide)) (takeCase (fun _ => quick 503026087053481 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 28975932575005 28183642636800 [67] := branch (takeCase (fun _ => quick 49350308488643 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [41, 67] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 9669715315 9416749440 [67] := branch (takeCase (fun _ => quick 15165254093 (by decide)) (takeCase (fun _ => quick 959638511663 (by decide)) (takeCase (fun _ => quick 340808312326949 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 396458327915 386310935360 [67] := branch (takeCase (fun _ => quick 4479395898373 (by decide)) (takeCase (fun _ => quick 95147779766551 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 16254791444515 15838972558080 [67] := branch (takeCase (fun _ => quick 142701584647037 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 666446449225115 649398099089600 [67] := branch (takeCase (fun _ => quick 3460156079545141 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [41, 67] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 222403452245 216602265600 [67] := branch (takeCase (fun _ => quick 817367174587 (by decide)) (takeCase (fun _ => quick 41806738161961 (by decide)) (takeCase (fun _ => quick 12060717429106723 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 9118541542045 8885850086400 [67] := branch (takeCase (fun _ => quick 44475374713667 (by decide)) (takeCase (fun _ => quick 1100997301515521 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 373860203223845 364325010739200 [67] := branch (takeCase (fun _ => quick 3981763366219147 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [41, 67] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5115279401635 4981869137280 [67] := branch (takeCase (fun _ => quick 63930098875901 (by decide)) (takeCase (fun _ => quick 2099733856234943 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 209726455467035 204375250560320 [67] := branch (takeCase (fun _ => quick 1649556952402101 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [41, 67] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 117651426237605 114583007185920 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [41, 67] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [41, 67] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 41, 67] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 7988025695 7765043328 [67] := branch (takeCase (fun _ => quick 297074466889 (by decide)) (takeCase (fun _ => quick 18205695508099 (by decide)) (takeCase (fun _ => quick 373690574311105 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 327509053495 318551658432 [67] := branch (takeCase (fun _ => quick 17083053984545 (by decide)) (takeCase (fun _ => quick 587445521994827 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 13427871193295 13060802877696 [67] := branch (takeCase (fun _ => quick 325535903549497 (by decide)) (takeCase (fun _ => quick 14106432168256723 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 550542718925095 535493102867520 [67] := branch (takeCase (fun _ => quick 6678698167671953 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [41, 67] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 183724590985 178919540016 [67] := branch (takeCase (fun _ => quick 2275188505823 (by decide)) (takeCase (fun _ => quick 43548792433829 (by decide)) (takeCase (fun _ => quick 6679462718888807 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 7532708230385 7339961129704 [67] := branch (takeCase (fun _ => quick 219476930243527 (by decide)) (takeCase (fun _ => quick 11578175373304165 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 308841037445785 300942666306912 [67] := branch (takeCase (fun _ => quick 17575728212986799 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [41, 67] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4225665592655 4115472963840 [67] := branch (takeCase (fun _ => quick 48276232273081 (by decide)) (takeCase (fun _ => quick 3301636982627923 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 173252289298855 168832378968960 [67] := branch (takeCase (fun _ => quick 1006207514029073 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [41, 67] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 97190308631065 94656201711792 [67] := branch (takeCase (fun _ => quick 2330009608941935 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [41, 67] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [41, 67] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 41, 67] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 151772488205 147535879680 [67] := branch (takeCase (fun _ => quick 1161360233395 (by decide)) (takeCase (fun _ => quick 78559270397905 (by decide)) (takeCase (fun _ => quick 5660835602927707 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6222672016405 6052483825920 [67] := branch (takeCase (fun _ => quick 6375213163643 (by decide)) (takeCase (fun _ => quick 1780248081891689 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 255129552672605 248155349621760 [67] := branch (takeCase (fun _ => quick 2329428177442819 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [41, 67] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3490767228715 3399472560960 [67] := branch (takeCase (fun _ => quick 159542182085 (by decide)) (takeCase (fun _ => quick 2641544776281815 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 143121456377315 139459314822240 [67] := branch (takeCase (fun _ => quick 1240799531171005 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [41, 67] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 80287646260445 78194016230400 [67] := branch (takeCase (fun _ => quick 1000481092664707 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [41, 67] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [41, 67] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 41, 67] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2883677275895 2803181770368 [67] := branch (takeCase (fun _ => quick 144637292407777 (by decide)) (takeCase (fun _ => quick 6077574109691275 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 118230768311695 114997195008192 [67] := branch (takeCase (fun _ => quick 2874285398668025 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [41, 67] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 66324577345585 64589979958896 [67] := branch (takeCase (fun _ => quick 1695591539893703 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [41, 67] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [41, 67] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 41, 67] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 54789868242005 53260453693440 [67] := branch (takeCase (fun _ => quick 62674390287547 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [41, 67] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [41, 67] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 41, 67] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1041007496598095 1011948620231808 [67] := branch (takeCase (fun _ => quick 26695035876742585 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [41, 67] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [41, 67] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 41, 67] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [41, 67] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 41, 67] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [41, 67] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 41, 67] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 41, 67] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_69 : safe 1014370955 1003484160 1 69 48 :=
  scan_sound 1014370955 1003484160 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(12284075023,0),(3,0),(14714635907,0),(65,0),(3,0),(13743213773,0),(1265109259,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8924040913,0),(3,0),(20601438821,0),(7,0),(3,0),(115,0),(4630596589,0),(3,0),(11,0),(5,0),(3,0),(18557170739,0),(95,0),(3,0),(5,0),(4421837755,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_165 : safe 1014370955 1003484160 1 165 11 :=
  scan_sound 1014370955 1003484160 1 165 [(3,0),(22967277497,0),(13,0),(3,0),(32924826443,0),(5,0),(3,0),(16489756949,0),(65,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1014370955 1003484160 1 := block (n:=59) (join z_2_1_1_1_11_69 z_2_1_1_1_11_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_69 : safe 1014370955 1003484160 2 69 48 :=
  scan_sound 1014370955 1003484160 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(1192590661231,0),(3,0),(1646849286343,0),(134242989343,0),(3,0),(65,0),(1356131147863,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(14752742575,0),(3,0),(1914949051639,0),(7,0),(3,0),(3098560560895,0),(65,0),(3,0),(11,0),(5,0),(3,0),(2196731166631,0),(2256921723583,0),(3,0),(5,0),(3960783979063,0),(3,0),(7,0),(6365,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_165 : safe 1014370955 1003484160 2 165 11 :=
  scan_sound 1014370955 1003484160 2 165 [(3,0),(733737327775,0),(13,0),(3,0),(180762941143,0),(5,0),(3,0),(6189209057047,0),(1389494330599,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1014370955 1003484160 2 := block (n:=59) (join z_2_1_1_1_12_69 z_2_1_1_1_12_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_69 : safe 1014370955 1003484160 3 69 48 :=
  scan_sound 1014370955 1003484160 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(129002815667407,0),(3,0),(155673811536827,0),(65,0),(3,0),(177092291370677,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(252273990672337,0),(3,0),(263638642438013,0),(7,0),(3,0),(115,0),(510677889741589,0),(3,0),(11,0),(5,0),(3,0),(325760033137739,0),(1235,0),(3,0),(5,0),(345695631277027,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_165 : safe 1014370955 1003484160 3 165 11 :=
  scan_sound 1014370955 1003484160 3 165 [(3,0),(137020766197577,0),(13,0),(3,0),(205,0),(5,0),(3,0),(52662832569869,0),(65,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1014370955 1003484160 3 := block (n:=59) (join z_2_1_1_1_13_69 z_2_1_1_1_13_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_69 : safe 1014370955 1003484160 4 69 48 :=
  scan_sound 1014370955 1003484160 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11017794769025839,0),(3,0),(11552034624101791,0),(13315499382110095,0),(3,0),(7787937987319135,0),(25130090837716159,0),(3,0),(10113208045363567,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(31876428901485487,0),(3,0),(53039811916024831,0),(7,0),(3,0),(34405102269552463,0),(205,0),(3,0),(11,0),(5,0),(3,0),(1424890444469599,0),(51637105840874191,0),(3,0),(5,0),(14664546695232127,0),(3,0),(7,0),(37355837223164287,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_165 : safe 1014370955 1003484160 4 165 11 :=
  scan_sound 1014370955 1003484160 4 165 [(3,0),(7202272130329231,0),(13,0),(3,0),(126329249631490495,0),(5,0),(3,0),(173092182763910719,0),(161661590424607711,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1014370955 1003484160 4 := block (n:=59) (join z_2_1_1_1_14_69 z_2_1_1_1_14_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_69 : safe 1014370955 1003484160 5 69 8 :=
  scan_sound 1014370955 1003484160 5 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 1014370955 1003484160 5 := block (n:=8) z_2_1_1_1_15_69 (by decide)
private lemma b_2_1_1_1_16 : barrier 1014370955 1003484160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1014370955 1003484160 [] := by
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
private lemma z_2_1_1_1_21_69 : safe 67962853985 67248195840 1 69 48 :=
  scan_sound 67962853985 67248195840 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(1150808501317,0),(3,0),(227409932993,0),(65,0),(3,0),(1058591407535,0),(21930782617,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1672174976347,0),(3,0),(1468344724535,0),(7,0),(3,0),(115,0),(1801451809807,0),(3,0),(11,0),(5,0),(3,0),(725534356817,0),(95,0),(3,0),(5,0),(1248480641833,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_165 : safe 67962853985 67248195840 1 165 13 :=
  scan_sound 67962853985 67248195840 1 165 [(3,0),(419252940371,0),(13,0),(3,0),(80988112985,0),(5,0),(3,0),(1649852493767,0),(65,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 67962853985 67248195840 1 := block (n:=61) (join z_2_1_1_1_21_69 z_2_1_1_1_21_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_69 : safe 67962853985 67248195840 2 69 48 :=
  scan_sound 67962853985 67248195840 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(105466741007461,0),(3,0),(41354299105837,0),(8346483912181,0),(3,0),(65,0),(107379775884637,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(23528960644645,0),(3,0),(187829156910397,0),(7,0),(3,0),(153313429159573,0),(65,0),(3,0),(11,0),(5,0),(3,0),(294990208735693,0),(141748140139477,0),(3,0),(5,0),(204980795692285,0),(3,0),(7,0),(6365,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_165 : safe 67962853985 67248195840 2 165 13 :=
  scan_sound 67962853985 67248195840 2 165 [(3,0),(311111107370869,0),(13,0),(3,0),(155270954796253,0),(5,0),(3,0),(400865869423261,0),(13724189296525,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 67962853985 67248195840 2 := block (n:=61) (join z_2_1_1_1_22_69 z_2_1_1_1_22_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_69 : safe 67962853985 67248195840 3 69 48 :=
  scan_sound 67962853985 67248195840 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(5816058469437061,0),(3,0),(11734871396779817,0),(65,0),(3,0),(8497201223518631,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(92441213982811,0),(3,0),(11201071343015231,0),(7,0),(3,0),(115,0),(36351006082553287,0),(3,0),(11,0),(5,0),(3,0),(44355938528118617,0),(1235,0),(3,0),(5,0),(51007393714214881,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_165 : safe 67962853985 67248195840 3 165 13 :=
  scan_sound 67962853985 67248195840 3 165 [(3,0),(19236059109799811,0),(13,0),(3,0),(205,0),(5,0),(3,0),(31115402768489327,0),(65,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 67962853985 67248195840 3 := block (n:=61) (join z_2_1_1_1_23_69 z_2_1_1_1_23_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_69 : safe 67962853985 67248195840 4 69 9 :=
  scan_sound 67962853985 67248195840 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 67962853985 67248195840 4 := block (n:=9) z_2_1_1_1_24_69 (by decide)
private lemma b_2_1_1_1_25 : barrier 67962853985 67248195840 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 67962853985 67248195840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 67962853985 67248195840 [] := by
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

private lemma row_2_1_1_1 : certified 15139865 14757120 [67] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 440861377399 (by decide)) (takeCase (fun _ => quick 40399095034813 (by decide)) (takeCase (fun _ => quick 1513566959119615 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_69 : safe 41589209155 41166743040 1 69 48 :=
  scan_sound 41589209155 41166743040 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(544851496651,0),(65,0),(3,0),(446893343749,0),(184592688659,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(598752022121,0),(3,0),(399712948189,0),(7,0),(3,0),(115,0),(414853760549,0),(3,0),(11,0),(5,0),(3,0),(51046397179,0),(95,0),(3,0),(5,0),(573596599619,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_165 : safe 41589209155 41166743040 1 165 16 :=
  scan_sound 41589209155 41166743040 1 165 [(3,0),(731821112593,0),(13,0),(3,0),(583939228243,0),(5,0),(3,0),(351586680589,0),(65,0),(3,0),(5,0),(11,0),(3,0),(11888498857,0),(728109290711,0),(3,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 41589209155 41166743040 1 := block (n:=64) (join z_2_1_1_2_11_69 z_2_1_1_2_11_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_69 : safe 41589209155 41166743040 2 69 48 :=
  scan_sound 41589209155 41166743040 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(21078201980783,0),(3092276082695,0),(3,0),(65,0),(38026469865599,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5601187432727,0),(3,0),(4057504058399,0),(7,0),(3,0),(90429209277671,0),(65,0),(3,0),(11,0),(5,0),(3,0),(96732187152719,0),(141446997869735,0),(3,0),(5,0),(53390521315679,0),(3,0),(7,0),(6365,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_165 : safe 41589209155 41166743040 2 165 16 :=
  scan_sound 41589209155 41166743040 2 165 [(3,0),(174973048284551,0),(13,0),(3,0),(85593412579583,0),(5,0),(3,0),(83027005538111,0),(80647260747407,0),(3,0),(5,0),(11,0),(3,0),(845,0),(17805808031639,0),(3,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 41589209155 41166743040 2 := block (n:=64) (join z_2_1_1_2_12_69 z_2_1_1_2_12_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_69 : safe 41589209155 41166743040 3 69 48 :=
  scan_sound 41589209155 41166743040 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(4754253415854403,0),(65,0),(3,0),(3487222356372397,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11515055970121577,0),(3,0),(4800905974136629,0),(7,0),(3,0),(115,0),(6388547049031949,0),(3,0),(11,0),(5,0),(3,0),(5842885236528979,0),(1235,0),(3,0),(5,0),(22965544609871147,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_165 : safe 41589209155 41166743040 3 165 16 :=
  scan_sound 41589209155 41166743040 3 165 [(3,0),(28762142036468257,0),(13,0),(3,0),(205,0),(5,0),(3,0),(16195963520162629,0),(65,0),(3,0),(5,0),(11,0),(3,0),(8221108973356585,0),(43752560235055703,0),(3,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 41589209155 41166743040 3 := block (n:=64) (join z_2_1_1_2_13_69 z_2_1_1_2_13_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_69 : safe 41589209155 41166743040 4 69 14 :=
  scan_sound 41589209155 41166743040 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 41589209155 41166743040 4 := block (n:=14) z_2_1_1_2_14_69 (by decide)
private lemma b_2_1_1_2_15 : barrier 41589209155 41166743040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 41589209155 41166743040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 41589209155 41166743040 [] := by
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

private lemma row_2_1_1_2 : certified 620734465 605393280 [67] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 481647192221 (by decide)) (takeCase (fun _ => quick 20741424289439 (by decide)) (takeCase (fun _ => quick 60519502495349 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 25450113065 24821475840 [67] := branch (takeCase (fun _ => quick 10832505919 (by decide)) (takeCase (fun _ => quick 18708886006357 (by decide)) (takeCase (fun _ => quick 1185143278138759 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1043454635665 1017680860800 [67] := branch (takeCase (fun _ => quick 7579882744871 (by decide)) (takeCase (fun _ => quick 596553101193293 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 42781640062265 41724915644160 [67] := branch (takeCase (fun _ => quick 166212478980559 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [41, 67] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_69 : safe 23330531965 23121947520 1 69 48 :=
  scan_sound 23330531965 23121947520 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(458465431895,0),(3,0),(245370633955,0),(7,0),(3,0),(115,0),(246818470043,0),(3,0),(11,0),(5,0),(3,0),(215356109893,0),(95,0),(3,0),(5,0),(647204663549,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_165 : safe 23330531965 23121947520 1 165 30 :=
  scan_sound 23330531965 23121947520 1 165 [(3,0),(235674255535,0),(13,0),(3,0),(487482156013,0),(5,0),(3,0),(800842859443,0),(65,0),(3,0),(5,0),(11,0),(3,0),(723217594135,0),(860205332585,0),(3,0),(632599463701,0),(623685484943,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4709314451,0),(3,0),(5,0),(7,0),(3,0),(13,0),(67331005943,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 23330531965 23121947520 1 := block (n:=78) (join z_2_1_2_1_11_69 z_2_1_2_1_11_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_69 : safe 23330531965 23121947520 2 69 48 :=
  scan_sound 23330531965 23121947520 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8736714923561,0),(3,0),(37499635518881,0),(7,0),(3,0),(33756579332057,0),(65,0),(3,0),(11,0),(5,0),(3,0),(71876034727025,0),(9277934682521,0),(3,0),(5,0),(65346098010593,0),(3,0),(7,0),(6365,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_165 : safe 23330531965 23121947520 2 165 30 :=
  scan_sound 23330531965 23121947520 2 165 [(3,0),(10773552744761,0),(13,0),(3,0),(85968989088833,0),(5,0),(3,0),(16693456514561,0),(84321816070193,0),(3,0),(5,0),(11,0),(3,0),(845,0),(81570349595561,0),(3,0),(95,0),(60382765373561,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(121573718596073,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 23330531965 23121947520 2 := block (n:=78) (join z_2_1_2_1_12_69 z_2_1_2_1_12_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_69 : safe 23330531965 23121947520 3 69 48 :=
  scan_sound 23330531965 23121947520 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8899584702851159,0),(3,0),(8638383883861387,0),(7,0),(3,0),(115,0),(12507942555281843,0),(3,0),(11,0),(5,0),(3,0),(9418715260838893,0),(1235,0),(3,0),(5,0),(3640092049315349,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_165 : safe 23330531965 23121947520 3 165 30 :=
  scan_sound 23330531965 23121947520 3 165 [(3,0),(5430114961842079,0),(13,0),(3,0),(205,0),(5,0),(3,0),(6127558004496763,0),(65,0),(3,0),(5,0),(11,0),(3,0),(16286376819009943,0),(6349214839258601,0),(3,0),(16652512927286749,0),(25100994663111743,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3349640451488795,0),(3,0),(5,0),(7,0),(3,0),(13,0),(30417932063597111,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 23330531965 23121947520 3 := block (n:=78) (join z_2_1_2_1_13_69 z_2_1_2_1_13_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_69 : safe 23330531965 23121947520 4 69 20 :=
  scan_sound 23330531965 23121947520 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 23330531965 23121947520 4 := block (n:=20) z_2_1_2_1_14_69 (by decide)
private lemma b_2_1_2_1_15 : barrier 23330531965 23121947520 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 23330531965 23121947520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 23330531965 23121947520 [] := by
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

private lemma row_2_1_2_1 : certified 348216895 340028640 [67] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 122158075043 (by decide)) (takeCase (fun _ => quick 18438435958433 (by decide)) (takeCase (fun _ => quick 661404000672683 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 14276892695 13949270160 [67] := branch (takeCase (fun _ => quick 46984406593 (by decide)) (takeCase (fun _ => quick 5656443256075 (by decide)) (takeCase (fun _ => quick 321958545237433 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 585352600495 571928172480 [67] := branch (takeCase (fun _ => quick 1472456442137 (by decide)) (takeCase (fun _ => quick 227651096857139 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 23999456620295 23449063167600 [67] := branch (takeCase (fun _ => quick 112482415678897 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 983977721432095 961411597967520 [67] := branch (takeCase (fun _ => quick 8028750955772297 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [41, 67] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8008988585 7821273600 [67] := branch (takeCase (fun _ => quick 63705913279 (by decide)) (takeCase (fun _ => quick 1534574178517 (by decide)) (takeCase (fun _ => quick 451919469575431 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 328368531985 320858438400 [67] := branch (takeCase (fun _ => quick 3017760291239 (by decide)) (takeCase (fun _ => quick 63120063469517 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 13463109811385 13155382195200 [67] := branch (takeCase (fun _ => quick 166021666371919 (by decide)) (takeCase (fun _ => quick 440336178532357 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 551987502266785 539370856224000 [67] := branch (takeCase (fun _ => quick 4294455190378679 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [41, 67] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 184206737455 179889907680 [67] := branch (takeCase (fun _ => quick 861487212569 (by decide)) (takeCase (fun _ => quick 9222684306515 (by decide)) (takeCase (fun _ => quick 8062577243621777 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 7552476235655 7379769307920 [67] := branch (takeCase (fun _ => quick 64302090090289 (by decide)) (takeCase (fun _ => quick 2150543342531275 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 309651525661855 302574824717760 [67] := branch (takeCase (fun _ => quick 625800196353161 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [41, 67] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4236754961465 4137468491520 [67] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 173706953420065 169734719306880 [67] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [41, 67] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 97445364113695 95161775919840 [67] := branch (takeCase (fun _ => quick 680800620150281 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [41, 67] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [41, 67] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 41, 67] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_69 : safe 19273048145 19116373248 1 69 48 :=
  scan_sound 19273048145 19116373248 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(1890729463463,0),(7,0),(3,0),(23,0),(220144065535,0),(3,0),(11,0),(5,0),(3,0),(239753108321,0),(19,0),(3,0),(5,0),(2002558613689,0),(3,0),(7,0),(41,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_165 : safe 19273048145 19116373248 1 165 41 :=
  scan_sound 19273048145 19116373248 1 165 [(3,0),(849902891651,0),(13,0),(3,0),(805840587497,0),(5,0),(3,0),(372579540791,0),(13,0),(3,0),(5,0),(11,0),(3,0),(2292435815627,0),(1050778835893,0),(3,0),(3063347708657,0),(181434877411,0),(3,0),(7,0),(5,0),(3,0),(11,0),(279835016599,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1889411185195,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(591945564635,0),(2338283313349,0),(3,0),(5,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 19273048145 19116373248 1 := block (n:=89) (join z_2_2_1_1_11_69 z_2_2_1_1_11_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_69 : safe 19273048145 19116373248 2 69 48 :=
  scan_sound 19273048145 19116373248 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(96593998861069,0),(7,0),(3,0),(97274245030885,0),(13,0),(3,0),(11,0),(5,0),(3,0),(141004363051933,0),(355917588503077,0),(3,0),(5,0),(47571491303629,0),(3,0),(7,0),(1273,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_165 : safe 19273048145 19116373248 2 165 41 :=
  scan_sound 19273048145 19116373248 2 165 [(3,0),(352417604982469,0),(13,0),(3,0),(61856180928685,0),(5,0),(3,0),(200962154254189,0),(18689880328285,0),(3,0),(5,0),(11,0),(3,0),(169,0),(449362738854133,0),(3,0),(19,0),(30825439191301,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(770458406866741,0),(3,0),(891360299159245,0),(636703023075325,0),(3,0),(898937790355237,0),(5,0),(3,0),(19,0),(1045760827178773,0),(3,0),(5,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 19273048145 19116373248 2 := block (n:=89) (join z_2_2_1_1_12_69 z_2_2_1_1_12_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_69 : safe 19273048145 19116373248 3 69 48 :=
  scan_sound 19273048145 19116373248 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(39419337132788783,0),(7,0),(3,0),(115,0),(6391677504711991,0),(3,0),(11,0),(5,0),(3,0),(4442528790106601,0),(247,0),(3,0),(5,0),(12419751544115953,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_165 : safe 19273048145 19116373248 3 165 41 :=
  scan_sound 19273048145 19116373248 3 165 [(3,0),(744658903592627,0),(13,0),(3,0),(205,0),(5,0),(3,0),(14057635222732127,0),(13,0),(3,0),(5,0),(11,0),(3,0),(69016382307552587,0),(4487519857777717,0),(3,0),(22691486724898073,0),(5336677911191251,0),(3,0),(7,0),(5,0),(3,0),(11,0),(69134345200310143,0),(3,0),(5,0),(7,0),(3,0),(13,0),(14702337908255083,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(171788823132290149,0),(3,0),(5,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 19273048145 19116373248 3 := block (n:=89) (join z_2_2_1_1_13_69 z_2_2_1_1_13_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_69 : safe 19273048145 19116373248 4 69 22 :=
  scan_sound 19273048145 19116373248 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 19273048145 19116373248 4 := block (n:=22) z_2_2_1_1_14_69 (by decide)
private lemma b_2_2_1_1_15 : barrier 19273048145 19116373248 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 19273048145 19116373248 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 19273048145 19116373248 [] := by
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

private lemma row_2_2_1_1 : certified 287657435 281123136 [67] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 505942712551 (by decide)) (takeCase (fun _ => quick 4773100434829 (by decide)) (takeCase (fun _ => quick 4922740188301423 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 11793954835 11532741984 [67] := branch (takeCase (fun _ => quick 71085609197 (by decide)) (takeCase (fun _ => quick 25580338438799 (by decide)) (takeCase (fun _ => quick 494027218413509 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 483552148235 472849114752 [67] := branch (takeCase (fun _ => quick 27828057335461 (by decide)) (takeCase (fun _ => quick 1027620057617527 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 19825638077635 19386820398240 [67] := branch (takeCase (fun _ => quick 114619156041245 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 812851161183035 794859643021248 [67] := branch (takeCase (fun _ => quick 41911104363266773 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [41, 67] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6616121005 6477545592 [67] := branch (takeCase (fun _ => quick 277615470131 (by decide)) (takeCase (fun _ => quick 22665981787769 (by decide)) (takeCase (fun _ => quick 26050577083835 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 271260961205 265733596548 [67] := branch (takeCase (fun _ => quick 9592816350139 (by decide)) (takeCase (fun _ => quick 437068701684589 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 11121699409405 10895231685744 [67] := branch (takeCase (fun _ => quick 123300927542435 (by decide)) (takeCase (fun _ => quick 13098234029412257 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 455989675785605 446704653342780 [67] := branch (takeCase (fun _ => quick 1028101815453259 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [41, 67] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 152170783115 148995262080 [67] := branch (takeCase (fun _ => quick 958157558053 (by decide)) (takeCase (fun _ => quick 80386792844791 (by decide)) (takeCase (fun _ => quick 5478459997922749 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6239002107715 6112353251520 [67] := branch (takeCase (fun _ => quick 80484895178141 (by decide)) (takeCase (fun _ => quick 4085804134708703 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 255799086416315 250610030818560 [67] := branch (takeCase (fun _ => quick 3042258334487893 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [41, 67] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3499928011645 3426902741304 [67] := branch (takeCase (fun _ => quick 68032365067427 (by decide)) (takeCase (fun _ => quick 5246938583942849 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 143497048477445 140584605315876 [67] := branch (takeCase (fun _ => quick 6059611423521163 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [41, 67] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 80498344267835 78818774763456 [67] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [41, 67] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [41, 67] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 41, 67] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5465491265 5342077440 [67] := branch (takeCase (fun _ => quick 40275623767 (by decide)) (takeCase (fun _ => quick 2724343030621 (by decide)) (takeCase (fun _ => quick 221272019179999 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 224085141865 219152367360 [67] := branch (takeCase (fun _ => quick 2637221233535 (by decide)) (takeCase (fun _ => quick 34509739245077 (by decide)) (takeCase (fun _ => quick 10181135589214919 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 9187490816465 8985374254080 [67] := branch (takeCase (fun _ => quick 103504676660071 (by decide)) (takeCase (fun _ => quick 6451729281727501 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 376687123475065 368400471609600 [67] := branch (takeCase (fun _ => quick 3952603250314511 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [41, 67] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 125706299095 123090367680 [67] := branch (takeCase (fun _ => quick 835014546881 (by decide)) (takeCase (fun _ => quick 13560486895019 (by decide)) (takeCase (fun _ => quick 2834988995222393 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5153958262895 5049635797920 [67] := branch (takeCase (fun _ => quick 63303911993689 (by decide)) (takeCase (fun _ => quick 1034552524952659 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 211312288778695 207037998437760 [67] := branch (takeCase (fun _ => quick 1380369358137137 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [41, 67] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2891244879185 2831301043200 [67] := branch (takeCase (fun _ => quick 4028362029799 (by decide)) (takeCase (fun _ => quick 852518384866957 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 118541040046585 116150754700800 [67] := branch (takeCase (fun _ => quick 1440975962582159 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [41, 67] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 66498632221255 65120146580160 [67] := branch (takeCase (fun _ => quick 734569918173617 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [41, 67] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [41, 67] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 41, 67] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 103844334035 101500209216 [67] := branch (takeCase (fun _ => quick 1374822722605 (by decide)) (takeCase (fun _ => quick 170549960795983 (by decide)) (takeCase (fun _ => quick 2881548963574405 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4257617695435 4163925249504 [67] := branch (takeCase (fun _ => quick 52135322582501 (by decide)) (takeCase (fun _ => quick 18230567177747639 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 174562325512835 170723351901312 [67] := branch (takeCase (fun _ => quick 8311044209450461 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [41, 67] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2388419682805 2338733987352 [67] := branch (takeCase (fun _ => quick 139287906086075 (by decide)) (takeCase (fun _ => quick 8317988666401529 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 97925206995005 95943777623988 [67] := branch (takeCase (fun _ => quick 1596507003031075 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [41, 67] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 54933652704515 53795110884480 [67] := branch (takeCase (fun _ => quick 174392621883997 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [41, 67] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [41, 67] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 41, 67] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1973042346665 1928504712960 [67] := branch (takeCase (fun _ => quick 1070530066111 (by decide)) (takeCase (fun _ => quick 890403725669077 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 80894736213265 79114610010240 [67] := branch (takeCase (fun _ => quick 144765652827815 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [41, 67] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 45379973973295 44435962761120 [67] := branch (takeCase (fun _ => quick 267502199129369 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [41, 67] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3_1 : certified 1043739401385785 1022107497868800 [67] := branch (takeCase (fun _ => quick 13235552248291279 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [41, 67] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [41, 67] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 41, 67] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 37487804586635 36641590284096 [67] := branch (takeCase (fun _ => quick 365127757713445 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [41, 67] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 862219505492605 844283309462712 [67] := branch (takeCase (fun _ => quick 22887396463971203 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [41, 67] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [41, 67] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 41, 67] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 712268287146065 696190216135680 [67] := branch (takeCase (fun _ => quick 9011339410419175 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [41, 67] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [41, 67] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 41, 67] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [41, 67] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 41, 67] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [41, 67] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 41, 67] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 41, 67] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_69 : safe 13186822415 13050777600 1 69 48 :=
  scan_sound 13186822415 13050777600 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(89282748811,0),(3,0),(130145285327,0),(65,0),(3,0),(169976582081,0),(118581841783,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2630161621,0),(3,0),(269622558137,0),(7,0),(3,0),(115,0),(20505183073,0),(3,0),(11,0),(5,0),(3,0),(88324394303,0),(95,0),(3,0),(5,0),(399868733671,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_165 : safe 13186822415 13050777600 1 165 15 :=
  scan_sound 13186822415 13050777600 1 165 [(3,0),(58642120541,0),(13,0),(3,0),(250152075959,0),(5,0),(3,0),(119454327593,0),(65,0),(3,0),(5,0),(11,0),(3,0),(321855044117,0),(225230366059,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 13186822415 13050777600 1 := block (n:=63) (join z_3_1_1_1_11_69 z_3_1_1_1_11_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_69 : safe 13186822415 13050777600 2 69 48 :=
  scan_sound 13186822415 13050777600 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(24490233702763,0),(3,0),(24658419882787,0),(1047852573403,0),(3,0),(65,0),(12260509456627,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(28847274545323,0),(3,0),(5495519013907,0),(7,0),(3,0),(33148592943163,0),(65,0),(3,0),(11,0),(5,0),(3,0),(20156038528387,0),(16204712731387,0),(3,0),(5,0),(28100771356243,0),(3,0),(7,0),(6365,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_165 : safe 13186822415 13050777600 2 165 15 :=
  scan_sound 13186822415 13050777600 2 165 [(3,0),(41579675323483,0),(13,0),(3,0),(23105984387443,0),(5,0),(3,0),(19778194846387,0),(44325658170307,0),(3,0),(5,0),(11,0),(3,0),(845,0),(83847828399403,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 13186822415 13050777600 2 := block (n:=63) (join z_3_1_1_1_12_69 z_3_1_1_1_12_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_69 : safe 13186822415 13050777600 3 69 48 :=
  scan_sound 13186822415 13050777600 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(2195235610180939,0),(3,0),(2580981711159527,0),(65,0),(3,0),(161133592512329,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(472788011428309,0),(3,0),(5846901834719537,0),(7,0),(3,0),(115,0),(4400062631843113,0),(3,0),(11,0),(5,0),(3,0),(8302414913611703,0),(1235,0),(3,0),(5,0),(1440074653327279,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_165 : safe 13186822415 13050777600 3 165 15 :=
  scan_sound 13186822415 13050777600 3 165 [(3,0),(6502604282964269,0),(13,0),(3,0),(205,0),(5,0),(3,0),(2805188475254273,0),(65,0),(3,0),(5,0),(11,0),(3,0),(7247097209342357,0),(3594426012251371,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 13186822415 13050777600 3 := block (n:=63) (join z_3_1_1_1_13_69 z_3_1_1_1_13_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_69 : safe 13186822415 13050777600 4 69 26 :=
  scan_sound 13186822415 13050777600 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(66711545208225067,0),(3,0),(70233630411622747,0),(123118986142006027,0),(3,0),(242422150484730907,0),(151901495168116987,0),(3,0),(192582856328099947,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 13186822415 13050777600 4 := block (n:=26) z_3_1_1_1_14_69 (by decide)
private lemma b_3_1_1_1_15 : barrier 13186822415 13050777600 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 13186822415 13050777600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 13186822415 13050777600 [] := by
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

private lemma row_3_1_1_1 : certified 196818245 191923200 [67] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 164659330681 (by decide)) (takeCase (fun _ => quick 8490280600723 (by decide)) (takeCase (fun _ => quick 166875569874289 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 8069548045 7873420800 [67] := branch (takeCase (fun _ => quick 27597443507 (by decide)) (takeCase (fun _ => quick 4276219959761 (by decide)) (takeCase (fun _ => quick 86361780762203 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 330851469845 322814822400 [67] := branch (takeCase (fun _ => quick 3930518408827 (by decide)) (takeCase (fun _ => quick 42214425753961 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 13564910263645 13235412288000 [67] := branch (takeCase (fun _ => quick 78814535611907 (by decide)) (takeCase (fun _ => quick 4097477176448321 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 556161320809445 542651908377600 [67] := branch (takeCase (fun _ => quick 917046403727947 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [41, 67] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_11_69 : safe 303296915545 300711667200 1 69 48 :=
  scan_sound 303296915545 300711667200 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1142227622387,0),(3,0),(5151118938799,0),(7,0),(3,0),(115,0),(6874395636551,0),(3,0),(11,0),(5,0),(3,0),(370538670361,0),(95,0),(3,0),(5,0),(7375669349297,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_11_165 : safe 303296915545 300711667200 1 165 35 :=
  scan_sound 303296915545 300711667200 1 165 [(3,0),(4784014114987,0),(13,0),(3,0),(4993549579873,0),(5,0),(3,0),(8845960640191,0),(65,0),(3,0),(5,0),(11,0),(3,0),(336291161779,0),(5091841078733,0),(3,0),(6608938244137,0),(1229440262411,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1750111502879,0),(3,0),(5,0),(7,0),(3,0),(13,0),(365706744083,0),(3,0),(95,0),(115,0),(3,0),(65,0)] (by decide)
private lemma b_3_1_2_1_11 : barrier 303296915545 300711667200 1 := block (n:=83) (join z_3_1_2_1_11_69 z_3_1_2_1_11_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_12_69 : safe 303296915545 300711667200 2 69 48 :=
  scan_sound 303296915545 300711667200 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(732613649469581,0),(3,0),(521527067351909,0),(7,0),(3,0),(979505195993981,0),(65,0),(3,0),(11,0),(5,0),(3,0),(677171659265909,0),(899476581724349,0),(3,0),(5,0),(842621533598501,0),(3,0),(7,0),(6365,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_12_165 : safe 303296915545 300711667200 2 165 35 :=
  scan_sound 303296915545 300711667200 2 165 [(3,0),(357890656375901,0),(13,0),(3,0),(938762387986181,0),(5,0),(3,0),(127926803258309,0),(37287532598069,0),(3,0),(5,0),(11,0),(3,0),(845,0),(2014942883150861,0),(3,0),(95,0),(1667796302240669,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(593896934191181,0),(3,0),(2114790069251621,0),(2840249759142869,0),(3,0),(1812990137484221,0)] (by decide)
private lemma b_3_1_2_1_12 : barrier 303296915545 300711667200 2 := block (n:=83) (join z_3_1_2_1_12_69 z_3_1_2_1_12_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_13_69 : safe 303296915545 300711667200 3 69 48 :=
  scan_sound 303296915545 300711667200 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(15738564521200883,0),(3,0),(111765766369136119,0),(7,0),(3,0),(115,0),(109644630314634431,0),(3,0),(11,0),(5,0),(3,0),(168732875150072161,0),(1235,0),(3,0),(5,0),(21720127701599273,0),(3,0),(7,0),(205,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_13_165 : safe 303296915545 300711667200 3 165 9 :=
  scan_sound 303296915545 300711667200 3 165 [(3,0),(243197608013498203,0),(13,0),(3,0),(205,0),(5,0),(3,0),(188763448457494951,0),(65,0)] (by decide)
private lemma b_3_1_2_1_13 : barrier 303296915545 300711667200 3 := block (n:=57) (join z_3_1_2_1_13_69 z_3_1_2_1_13_165) (by decide)
private lemma b_3_1_2_1_14 : barrier 303296915545 300711667200 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_2_1_15 : barrier 303296915545 300711667200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_2_1_16 : barrier 303296915545 300711667200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_2_1_1 : certified 303296915545 300711667200 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_3_1_2_1_11
  · exact b_3_1_2_1_12
  · exact b_3_1_2_1_13
  · exact b_3_1_2_1_14
  · exact b_3_1_2_1_15
  · exact b_3_1_2_1_16

private lemma row_3_1_2_1 : certified 4526819635 4422230400 [67] := branch (takeCase row_3_1_2_1_1 (takeCase (fun _ => quick 1940455525487 (by decide)) (takeCase (fun _ => quick 80920149686501 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 185599605035 181416737600 [67] := branch (takeCase (fun _ => quick 678005987269 (by decide)) (takeCase (fun _ => quick 45762879172567 (by decide)) (takeCase (fun _ => quick 834672558612061 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 7609583806435 7438191532800 [67] := branch (takeCase (fun _ => quick 47668648668989 (by decide)) (takeCase (fun _ => quick 795998470343807 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 311992936063835 304965958136000 [67] := branch (takeCase (fun _ => quick 4114767774245109 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [41, 67] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 104116851605 101719296000 [67] := branch (takeCase (fun _ => quick 930389557243 (by decide)) (takeCase (fun _ => quick 79377406628329 (by decide)) (takeCase (fun _ => quick 6026924700325987 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4268790915805 4172913024000 [67] := branch (takeCase (fun _ => quick 14863927579523 (by decide)) (takeCase (fun _ => quick 509940061432769 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 175020427548005 171091855872000 [67] := branch (takeCase (fun _ => quick 243124459846603 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [41, 67] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2394687586915 2339551804800 [67] := branch (takeCase (fun _ => quick 20786984429501 (by decide)) (takeCase (fun _ => quick 785044814985983 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 98182191063515 95977327611200 [67] := branch (takeCase (fun _ => quick 1130559975279221 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [41, 67] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 55077814499045 53809699507200 [67] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [41, 67] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [41, 67] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 41, 67] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3739546655 3656136960 [67] := branch (takeCase (fun _ => quick 48119373577 (by decide)) (takeCase (fun _ => quick 876815925955 (by decide)) (takeCase (fun _ => quick 149655847668097 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 153321412855 149988666240 [67] := branch (takeCase (fun _ => quick 1621719619553 (by decide)) (takeCase (fun _ => quick 76458876813707 (by decide)) (takeCase (fun _ => quick 3448466802577817 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 6286177927055 6149622366720 [67] := branch (takeCase (fun _ => quick 40944061146361 (by decide)) (takeCase (fun _ => quick 4146759933359635 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 257733295009255 252134604086400 [67] := branch (takeCase (fun _ => quick 2323800423061073 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [41, 67] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 86009573065 84243489120 [67] := branch (takeCase (fun _ => quick 202247099615 (by decide)) (takeCase (fun _ => quick 35877416904149 (by decide)) (takeCase (fun _ => quick 3456495367808039 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3526392495665 3455988851280 [67] := branch (takeCase (fun _ => quick 17098788039367 (by decide)) (takeCase (fun _ => quick 2078336143873981 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 144582092322265 141697548699840 [67] := branch (takeCase (fun _ => quick 740706322661999 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [41, 67] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1978220180495 1937752588800 [67] := branch (takeCase (fun _ => quick 20850670976377 (by decide)) (takeCase (fun _ => quick 13204489180051 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 81107027400295 79493993107200 [67] := branch (takeCase (fun _ => quick 351596913635537 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [41, 67] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 45499064151385 44568461881440 [67] := branch (takeCase (fun _ => quick 279500716583279 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [41, 67] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [41, 67] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 41, 67] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 71051386445 69476198400 [67] := branch (takeCase (fun _ => quick 761167431667 (by decide)) (takeCase (fun _ => quick 40344678882961 (by decide)) (takeCase (fun _ => quick 4004197956582043 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 2913106844245 2850178329600 [67] := branch (takeCase (fun _ => quick 38687161162427 (by decide)) (takeCase (fun _ => quick 1689533542471721 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 119437380614045 116858965708800 [67] := branch (takeCase (fun _ => quick 1201464345784387 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [41, 67] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1634181888235 1600847404800 [67] := branch (takeCase (fun _ => quick 10690340310149 (by decide)) (takeCase (fun _ => quick 379612957394327 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 67001457417635 65672859011200 [67] := branch (takeCase (fun _ => quick 186646231996669 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [41, 67] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 37586183429405 36822385152000 [67] := branch (takeCase (fun _ => quick 493050037159363 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [41, 67] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 864482218876315 846917753337600 [67] := branch (takeCase (fun _ => quick 10334178052670261 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [41, 67] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [41, 67] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 41, 67] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1349976342455 1320057365760 [67] := branch (takeCase (fun _ => quick 10190413623457 (by decide)) (takeCase (fun _ => quick 263927140692811 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 55349030040655 54153781933440 [67] := branch (takeCase (fun _ => quick 279778129736633 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [41, 67] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 31049455876465 30416321802720 [67] := branch (takeCase (fun _ => quick 179775724290311 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [41, 67] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 714137485158695 699630403852800 [67] := branch (takeCase (fun _ => quick 2879285469157777 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [41, 67] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [41, 67] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 41, 67] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 25649550506645 25081099545600 [67] := branch (takeCase (fun _ => quick 264067811596027 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [41, 67] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 589939661652835 577910335363200 [67] := branch (takeCase (fun _ => quick 3812430971786429 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [41, 67] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [41, 67] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 41, 67] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 487341459626255 476540900962560 [67] := branch (takeCase (fun _ => quick 2772124466026105 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [41, 67] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [41, 67] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 41, 67] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [41, 67] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 41, 67] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [41, 67] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 41, 67] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 41, 67] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2558637185 2495082240 [67] := branch (takeCase (fun _ => quick 9078999703 (by decide)) (takeCase (fun _ => quick 970253274397 (by decide)) (takeCase (fun _ => quick 88932658179871 (by decide)) (takeCase (fun _ => quick 2922997825603573 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 104904124585 102357778560 [67] := branch (takeCase (fun _ => quick 1347456887999 (by decide)) (takeCase (fun _ => quick 76569063470549 (by decide)) (takeCase (fun _ => quick 2606971426061831 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4301069107985 4196728327680 [67] := branch (takeCase (fun _ => quick 7050241582759 (by decide)) (takeCase (fun _ => quick 3668809966260685 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 176343833427385 172065920841600 [67] := branch (takeCase (fun _ => quick 1177864974046799 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [41, 67] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 58848655255 57490853280 [67] := branch (takeCase (fun _ => quick 441832644353 (by decide)) (takeCase (fun _ => quick 23008942336139 (by decide)) (takeCase (fun _ => quick 3404082520912697 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2412794865455 2358493814320 [67] := branch (takeCase (fun _ => quick 24782883976345 (by decide)) (takeCase (fun _ => quick 197004915384595 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 98924589483655 96699615216960 [67] := branch (takeCase (fun _ => quick 243291020200433 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [41, 67] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1353519070865 1322393587200 [67] := branch (takeCase (fun _ => quick 6754503818791 (by decide)) (takeCase (fun _ => quick 121354436827213 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 55494281905465 54249622636800 [67] := branch (takeCase (fun _ => quick 192365513402831 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [41, 67] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 31130938629895 30415156467360 [67] := branch (takeCase (fun _ => quick 305046580692977 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [41, 67] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 716011588487585 699548702711040 [67] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [41, 67] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [41, 67] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 41, 67] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 48614106515 47531316672 [67] := branch (takeCase (fun _ => quick 36196914157 (by decide)) (takeCase (fun _ => quick 47865285563791 (by decide)) (takeCase (fun _ => quick 2335383158757445 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1993178367115 1949915681568 [67] := branch (takeCase (fun _ => quick 131474602548005 (by decide)) (takeCase (fun _ => quick 38399537848823 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 81720313051715 79947674642304 [67] := branch (takeCase (fun _ => quick 3981387556983709 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [41, 67] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1118124449845 1095200754984 [67] := branch (takeCase (fun _ => quick 60258539415227 (by decide)) (takeCase (fun _ => quick 1325618252598113 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 45843102443645 44929307162796 [67] := branch (takeCase (fun _ => quick 881270817562675 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [41, 67] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 25716862346435 25191597836160 [67] := branch (takeCase (fun _ => quick 81285987737629 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [41, 67] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 591487833968005 579408730703208 [67] := branch (takeCase (fun _ => quick 24453832905863723 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [41, 67] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [41, 67] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 41, 67] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 923668023785 903219770880 [67] := branch (takeCase (fun _ => quick 1761069400063 (by decide)) (takeCase (fun _ => quick 131001239930773 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 37870388975185 37053515838720 [67] := branch (takeCase (fun _ => quick 191661499370471 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [41, 67] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 21244364547055 20811688887360 [67] := branch (takeCase (fun _ => quick 9333916379225 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 871018946429255 853774760783840 [67] := branch (takeCase (fun _ => quick 137966713356209 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [41, 67] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 488620384582265 478706478566400 [67] := branch (takeCase (fun _ => quick 6481083601336591 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [41, 67] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [41, 67] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 41, 67] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 17549692451915 17161300400832 [67] := branch (takeCase (fun _ => quick 730645046112229 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 719537390528515 704021918824608 [67] := branch (takeCase (fun _ => quick 18221714857667165 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [41, 67] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 403642926394045 395424963402504 [67] := branch (takeCase (fun _ => quick 6109727734545923 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [41, 67] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [41, 67] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 41, 67] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 333444156586385 326064832369920 [67] := branch (takeCase (fun _ => quick 138519303893287 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [41, 67] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [41, 67] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 41, 67] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [41, 67] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 41, 67] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [41, 67] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [41, 67] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 41, 67] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [41, 67] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 41, 67] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 41, 67] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 33262283405 32436149760 [67] := branch (takeCase (fun _ => quick 378558721075 (by decide)) (takeCase (fun _ => quick 19805837835601 (by decide)) (takeCase (fun _ => quick 230792118228187 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1363753619605 1330654429440 [67] := branch (takeCase (fun _ => quick 1838827883771 (by decide)) (takeCase (fun _ => quick 738699537642473 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 55913898403805 54557603896320 [67] := branch (takeCase (fun _ => quick 56520970619011 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [41, 67] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 765032518315 747382950720 [67] := branch (takeCase (fun _ => quick 2922173986373 (by decide)) (takeCase (fun _ => quick 547603136161175 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 31366333250915 30660495811680 [67] := branch (takeCase (fun _ => quick 92760994291261 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [41, 67] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 17595747921245 17191159372800 [67] := branch (takeCase (fun _ => quick 195193542843907 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 721425664771045 705246847603200 [67] := branch (takeCase (fun _ => quick 3162958490081867 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [41, 67] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 404702202188635 395398017080640 [67] := branch (takeCase (fun _ => quick 4446496302067445 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [41, 67] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [41, 67] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 41, 67] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 631983384695 617908652928 [67] := branch (takeCase (fun _ => quick 7310204876641 (by decide)) (takeCase (fun _ => quick 2236108404586123 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 25911318772495 25348966880832 [67] := branch (takeCase (fun _ => quick 497047185700217 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [41, 67] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 14535617847985 14237645211216 [67] := branch (takeCase (fun _ => quick 565883356381127 (by decide)) (takeCase (fun _ => quick 49771778561619725 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 595960331767385 584082445212504 [67] := branch (takeCase (fun _ => quick 8306130713091343 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [41, 67] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 334319210503655 327491586051840 [67] := branch (takeCase (fun _ => quick 2164922780360785 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [41, 67] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [41, 67] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 41, 67] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 12007684309205 11741886213120 [67] := branch (takeCase (fun _ => quick 53158021851451 (by decide)) (takeCase (fun _ => quick 9201875641538473 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 492315056677405 481696903457280 [67] := branch (takeCase (fun _ => quick 1747032720790211 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [41, 67] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 276176739111715 270552628160640 [67] := branch (takeCase (fun _ => quick 611561957764733 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [41, 67] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [41, 67] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 41, 67] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 228146001874895 223097459856768 [67] := branch (takeCase (fun _ => quick 14803611640208185 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [41, 67] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [41, 67] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [41, 67] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 41, 67] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [41, 67] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [41, 67] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 41, 67] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [41, 67] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [41, 67] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 41, 67] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [41, 67] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 41, 67] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 41, 67] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 432409684265 421670027520 [67] := branch (takeCase (fun _ => quick 1871921587519 (by decide)) (takeCase (fun _ => quick 273883111896661 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 17728797054865 17298510890880 [67] := branch (takeCase (fun _ => quick 23390798170919 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 726880679249465 709248986288640 [67] := branch (takeCase (fun _ => quick 6846265179733711 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [41, 67] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 9945422738095 9715980217440 [67] := branch (takeCase (fun _ => quick 56223390921497 (by decide)) (takeCase (fun _ => quick 6105868073985299 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 407762332261895 398586521777360 [67] := branch (takeCase (fun _ => quick 2576514559820465 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [41, 67] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 228744722976185 223485114585600 [67] := branch (takeCase (fun _ => quick 2388375734161999 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [41, 67] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [41, 67] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [41, 67] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 41, 67] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 8215784001035 8032814024256 [67] := branch (takeCase (fun _ => quick 390285333864613 (by decide)) (takeCase (fun _ => quick 13455153685773943 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 336847144042435 329536632471264 [67] := branch (takeCase (fun _ => quick 12813600797956253 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [41, 67] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 188963032023805 185089423142232 [67] := branch (takeCase (fun _ => quick 11078153838959843 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [41, 67] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [41, 67] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [41, 67] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 41, 67] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 156099896019665 152644549962240 [67] := branch (takeCase (fun _ => quick 1291761061905511 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [41, 67] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [41, 67] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [41, 67] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 41, 67] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [41, 67] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 41, 67] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [41, 67] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 41, 67] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [41, 67] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 41, 67] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 41, 67] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5621325895445 5481710438400 [67] := branch (takeCase (fun _ => quick 62172771445627 (by decide)) (takeCase (fun _ => quick 669254815799401 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 230474361713245 224880644889600 [67] := branch (takeCase (fun _ => quick 2117915039154947 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [41, 67] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 129290495595235 126307744684800 [67] := branch (takeCase (fun _ => quick 514567806796349 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [41, 67] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [41, 67] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 41, 67] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 106805192013455 104426583851520 [67] := branch (takeCase (fun _ => quick 295984048096249 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [41, 67] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [41, 67] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 41, 67] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [41, 67] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 41, 67] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [41, 67] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 41, 67] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [41, 67] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 41, 67] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 41, 67] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 73077236640785 71262235779840 [67] := branch (takeCase (fun _ => quick 325578652207015 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [41, 67] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [41, 67] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 41, 67] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [41, 67] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 41, 67] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [41, 67] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 41, 67] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [41, 67] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 41, 67] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 41, 67] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 950004076330205 926409065218560 [67] := branch (takeCase (fun _ => quick 8465815466620291 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [41, 67] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [41, 67] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 41, 67] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [41, 67] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 41, 67] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [41, 67] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 41, 67] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 41, 67] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [41, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [41, 67] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 41, 67] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [41, 67] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 41, 67] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 41, 67] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [41, 67] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 41, 67] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 41, 67] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [41, 67] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 41, 67] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 41, 67] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 41, 67] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 41, 67] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 41, 67] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 41, 67] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 41, 57, 65, 67, 69, 95, 115, 123, 195, 201, 205, 247, 285, 299, 335, 345, 437, 533, 615, 741, 779, 871, 897, 943, 1005, 1235, 1273, 1311, 1495, 1541, 1599, 2185, 2337, 2613, 2665, 2747, 2829, 3705, 3819, 3895, 4355, 4485, 4623, 4715, 5681, 6365, 6555, 7705, 7995, 8241, 10127, 11685, 12259, 13065, 13735, 14145, 16549, 17043, 17917, 19095, 20033, 23115, 28405, 29279, 30381, 35711, 36777, 41205, 49647, 50635, 52193, 53751, 60099, 61295, 63181, 82745, 85215, 87837, 89585, 100165, 107133, 146395, 151905, 156579, 178555, 183885, 189543, 232921, 248235, 260965, 268755, 300495, 315905, 380627, 439185, 535665, 678509, 698763, 782895, 821353, 947715, 1141881, 1164605, 1200439, 1903135, 2035527, 2464059, 3392545, 3493815, 3601317, 4106765, 5709405, 6002195, 10177635, 12320295, 15605707, 18006585, 46817121, 78028535]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 234085605 39 31 226530075 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 69 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*41^g*67^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*41^g*67^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 41 g*geomSum 67 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 234085605 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 41)) (Nat.le_self_pow hh.ne' 67))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 69^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 69^8 ≤ m := by
      rw [show 69^8=69^7*69 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 234085605*69^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 69 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 69) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=67) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*41^g*67^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*41^g) (67^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (41^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 41),
      sigSum (by norm_num : Nat.Prime 67)]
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
  have lim : 3*N*69^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 234085605 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*41^(g-1)*67^(h-1)*m
  have en : 3*N*m = 234085605*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 67) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (46817121*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 234085605*M = 46817121*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (46817121*M) := (show Odd 46817121 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 67 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (41, 1, false), (67, 1, false)] 69 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*41^e5*67^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := caseK
